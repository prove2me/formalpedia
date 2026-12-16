-- Prove2me | solution 1 for Chemotaxis.Paper3.exists_fullNonlinearRemainderFluxExpansionData_of_X2Sigma_ball_uniform
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:06:31.428181+00:00
-- url     : https://prove2.me/submissions/17b616a8-0ad0-4fad-8b0c-11593c5e576b

import Definitions.hex_2d.hex_74.Def_Chemotaxis_Paper3_IntervalDomainFluxDerivativeIntegrability
import Definitions.hex_31.hex_fd.Def_Chemotaxis_Paper3_IntervalDomainSignalRegularityConstruction
import Definitions.hex_34.hex_9c.Def_Chemotaxis_Paper3_IntervalDomainStrongEmbedding
import Definitions.hex_32.hex_67.Def_Chemotaxis_Paper3_IntervalDomainUniformNemytskiiConstants
import Mathlib
import Theorems.hex_52.hex_75.Thm_Chemotaxis_Paper3_exists_fullNonlinearRemainderFluxExpansionData_of_strong_slice_with_constants

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem IntervalDomainX2SigmaRealizationBounds.local_envelope_bounds
    {sigma uStar : ℝ} {w : intervalDomainPoint → ℝ}
    (H : IntervalDomainX2SigmaRealizationBounds sigma uStar w)
    (hsmall : intervalDomainX2SigmaDistance sigma uStar w ≤
      intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar) :
    let M := intervalDomainX2SigmaC1Envelope sigma *
      intervalDomainX2SigmaDistance sigma uStar w
    0 ≤ M ∧ M ≤ 1 ∧
      (∀ x, |w x - uStar| ≤ M) ∧
      (∀ x, intervalDomain.gradNorm (fun y => w y - uStar) x ≤ M) := by
  dsimp only
  let C := intervalDomainX2SigmaC1Envelope sigma
  let d := intervalDomainX2SigmaDistance sigma uStar w
  have hC : 0 < C := intervalDomainX2SigmaC1Envelope_pos sigma
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hsmallOne : d ≤ 1 / C :=
    hsmall.trans (min_le_right _ _)
  have hM1 : C * d ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hsmallOne hC.le
    field_simp [hC.ne'] at this
    exact this
  have hvalueTrace : intervalDomainX2SigmaValueTrace sigma ≤ C := by
    dsimp [C, intervalDomainX2SigmaC1Envelope]
    linarith [intervalDomainX2SigmaDerivativeTrace_nonneg sigma]
  have hderivTrace : intervalDomainX2SigmaDerivativeTrace sigma ≤ C := by
    dsimp [C, intervalDomainX2SigmaC1Envelope]
    linarith [intervalDomainX2SigmaValueTrace_nonneg sigma]
  refine ⟨mul_nonneg hC.le hd, hM1, ?_, ?_⟩
  · intro x
    calc
      |w x - uStar| ≤ intervalDomainX2SigmaValueTrace sigma * d := H.value_bound x
      _ ≤ C * d := mul_le_mul_of_nonneg_right hvalueTrace hd
  · intro x
    calc
      intervalDomain.gradNorm (fun y => w y - uStar) x ≤
          intervalDomainX2SigmaDerivativeTrace sigma * d := H.gradient_bound x
      _ ≤ C * d := mul_le_mul_of_nonneg_right hderivTrace hd
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {T t sigma uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hm : p.m = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t))
    (hsmall : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar) :
    ∃ H : FullNonlinearRemainderFluxExpansionData
        (paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v t),
      H.flux.bounds.M =
          intervalDomainX2SigmaC1Envelope sigma *
            intervalDomainX2SigmaDistance sigma uStar (u t) ∧
        H.flux.bounds.L =
          intervalDomainX2SigmaC1Envelope sigma *
            intervalDomainX2SigmaDistance sigma uStar (u t) ∧
        H.toL2Data.quadraticConstant =
          paper3FluxExpansionFullQuadraticConstant p uStar vStar
            (paper3UniformSignalStrongConstant p uStar heq.u_pos)
            (paper3UniformLogisticTaylorConstant p heq) := by
  let d := intervalDomainX2SigmaDistance sigma uStar (u t)
  let M := intervalDomainX2SigmaC1Envelope sigma * d
  have henv := Hreal.local_envelope_bounds hsmall
  have hM0 : 0 ≤ M := by simpa [M, d] using henv.1
  have hM1 : M ≤ 1 := by simpa [M, d] using henv.2.1
  have hvalue : ∀ x : intervalDomainPoint, |u t x - uStar| ≤ M := by
    simpa [M, d] using henv.2.2.1
  have hgrad : ∀ x : intervalDomainPoint,
      intervalDomain.gradNorm (fun y => u t y - uStar) x ≤ M := by
    exact henv.2.2.2
  have hdistPos : d ≤ intervalDomainX2SigmaPositivityRadius sigma uStar :=
    hsmall.trans (min_le_left _ _)
  have hnearAbs : ∀ x : intervalDomainPoint, |u t x - uStar| ≤ uStar / 2 := by
    intro x
    let Cinf := intervalDomainX2SigmaValueTrace sigma
    have hCinf : 0 ≤ Cinf := intervalDomainX2SigmaValueTrace_nonneg sigma
    have hden : 0 < 1 + Cinf := by linarith
    calc
      |u t x - uStar| ≤ Cinf * d := Hreal.value_bound x
      _ ≤ Cinf * intervalDomainX2SigmaPositivityRadius sigma uStar :=
        mul_le_mul_of_nonneg_left hdistPos hCinf
      _ = (uStar / 2) * (Cinf / (1 + Cinf)) := by
        dsimp [Cinf, intervalDomainX2SigmaPositivityRadius]
        field_simp [hden.ne']
      _ ≤ uStar / 2 := by
        have hfrac : Cinf / (1 + Cinf) ≤ 1 := by
          rw [div_le_one hden]
          linarith
        simpa using mul_le_mul_of_nonneg_left hfrac (by linarith [heq.u_pos])
  have hu_near : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) x ∈ Set.Icc (uStar / 2) (3 * uStar / 2) := by
    intro x hx
    let xp : intervalDomainPoint := ⟨x, hx⟩
    have ha := hnearAbs xp
    have hlift : intervalDomainLift (u t) x = u t xp := by
      simp [intervalDomainLift, xp, hx]
    rw [hlift]
    constructor
    · linarith [neg_le_of_abs_le ha]
    · linarith [le_of_abs_le ha]
  have hphi_sup : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3IntervalPerturbationProfile uStar (u t) x| ≤ M := by
    intro x hx
    let xp : intervalDomainPoint := ⟨x, hx⟩
    simpa [paper3IntervalPerturbationProfile, intervalDomainLift, xp, hx]
      using hvalue xp
  have hphiCont : ContinuousOn
      (paper3IntervalPerturbationProfile uStar (u t))
      (Set.Icc (0 : ℝ) 1) := by
    have huCont : ContinuousOn (intervalDomainLift (u t))
        (Set.Icc (0 : ℝ) 1) :=
      ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
    exact huCont.sub continuousOn_const
  have hphi : MemLp (paper3IntervalPerturbationProfile uStar (u t)) 2
      (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hphiCont
  have hphi_l2 : intervalL2Size
      (paper3IntervalPerturbationProfile uStar (u t)) ≤ M :=
    intervalL2Size_le_of_pointwise_abs_bound hM0 hphi
      (fun x hx => hphi_sup x (Set.Ioo_subset_Icc_self hx))
  have hphiInt : IntervalIntegrable
      (paper3IntervalPerturbationProfile uStar (u t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hphiCont
  have hreactCont : ContinuousOn
      (fun x => paper3LogisticReaction p (intervalDomainLift (u t) x))
      (Set.Icc (0 : ℝ) 1) := by
    have huC2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
    have huCont := huC2.continuousOn
    have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        intervalDomainLift (u t) x ≠ 0 := by
      intro x hx
      rw [intervalDomainLift_apply_of_mem _ hx]
      exact (hsol.u_pos_prime (x := (⟨x, hx⟩ : intervalDomainPoint)) ht.1 ht.2).ne'
    unfold paper3LogisticReaction
    exact huCont.mul (continuousOn_const.sub
      (continuousOn_const.mul
        (huCont.rpow_const (fun x hx => Or.inl (hpos x hx)))))
  have hreact : IntervalIntegrable
      (fun x => paper3LogisticReaction p (intervalDomainLift (u t) x))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hreactCont
  have hlogCont : ContinuousOn
      (paper3IntervalLogisticRemainderProfile p uStar (u t))
      (Set.Icc (0 : ℝ) 1) := by
    unfold paper3IntervalLogisticRemainderProfile paper3LogisticRemainder
    exact hreactCont.add (continuousOn_const.mul hphiCont)
  have hlogLp : MemLp
      (paper3IntervalLogisticRemainderProfile p uStar (u t)) 2
      (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hlogCont
  have hlog_meas : AEStronglyMeasurable
      (paper3IntervalLogisticRemainderProfile p uStar (u t))
      (intervalMeasure 1) := hlogLp.1
  have hwx : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (intervalDomainLift (u t)) x| ≤ M := by
    intro x hx
    let xp : intervalDomainPoint := ⟨x, Set.Ioo_subset_Icc_self hx⟩
    have hg := hgrad xp
    change |deriv (intervalDomainLift (fun y => u t y - uStar)) x| ≤ M at hg
    have hevent : Filter.EventuallyEq (nhds x)
        (intervalDomainLift (fun y => u t y - uStar))
        (fun y => intervalDomainLift (u t) y - uStar) := by
      refine Filter.eventuallyEq_of_mem
        (IsOpen.mem_nhds isOpen_Ioo hx) ?_
      intro y hy
      simp [intervalDomainLift, Set.Ioo_subset_Icc_self hy]
    rw [hevent.deriv_eq, deriv_sub_const] at hg
    exact hg
  rcases paper3SignalSourceRegularity_of_classical_slice hsol ht heq with
    ⟨⟨Hlin, Hquad⟩⟩
  let Hsplit := intervalSolutionSignalSplitData_of_classical_slice
    (p := p) (uStar := uStar) hsol ht
  let Csignal := paper3UniformSignalStrongConstant p uStar heq.u_pos
  let Klog := paper3UniformLogisticTaylorConstant p heq
  have hCsignal : 0 < Csignal := by
    simpa [Csignal] using
      paper3UniformSignalStrongConstant_pos p uStar heq.u_pos
  have hKlog : 0 < Klog := by
    simpa [Klog] using paper3UniformLogisticTaylorConstant_pos p heq
  have hsignal := paper3SignalComponents_strong_bounds_uniform
    p heq.u_pos hM0 (u t) hu_near hphi
      Hlin.profile_aestronglyMeasurable
      Hquad.profile_aestronglyMeasurable hphi_sup hphi_l2
  have hz1xxMem : MemLp (paper3LinearSignalLaplacian p uStar (u t)) 2
      (intervalMeasure 1) := by
    apply memLp_two_of_hasDerivAt_Ioo_and_abs_bound_Icc
      (mul_nonneg hCsignal.le hM0)
    · intro x hx
      exact paper3LinearSignalGradient_hasDerivAt_laplacian
        p uStar (u t) Hlin hx
    · intro x hx
      exact (hsignal x hx).2.2.1
  have hfluxDerivInt := paper3ChemFluxRemainder_deriv_intervalIntegrable
    (vStar := vStar) hsol ht hm Hlin hz1xxMem
  rcases exists_fullNonlinearRemainderFluxExpansionData_of_strong_slice_with_constants
      hsol ht hm heq Hsplit Hlin Hquad Csignal Klog hCsignal hKlog
        hsignal (paper3UniformLogisticTaylorConstant_bound p heq)
        hM0 hM1 hu_near hphi hphi_sup hphi_l2 hphiInt hreact hlog_meas
        hwx hfluxDerivInt with
    ⟨H, hHM, hHL, hconst⟩
  exact ⟨H, by simpa [M, d] using hHM,
    by simpa [M, d] using hHL, by simpa [Csignal, Klog] using hconst⟩
