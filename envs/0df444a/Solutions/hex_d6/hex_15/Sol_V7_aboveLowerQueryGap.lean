-- Prove2me | solution 1 for V7.aboveLowerQueryGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:04:23.599823+00:00
-- url     : https://prove2.me/submissions/2adc68e2-877f-4209-8e23-4166671d8844

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Theorems.hex_13.hex_a8.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_final_adversarialPoint_le
import Theorems.hex_5a.hex_a7.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_query_lower
import Theorems.hex_3c.hex_af.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_exists_global_minimizer_of_coercive_lp
import Theorems.hex_f6.hex_5c.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lower_gap_constant_identity
import Theorems.hex_f5.hex_6f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_convex_oneLipschitz
import Theorems.hex_35.hex_e0.Thm_V7_aboveLowerExactPairCompletion


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
namespace _root_.V7
theorem _root_.solution : AboveLowerQueryGapStatement := by
  intro p hp d T data hassum
  rcases hassum with ⟨hcompletion, hobjectiveConvex, hobjectiveGradient⟩
  let base := data.toLowerCompletionData
  rcases hcompletion with
    ⟨hp', hd, hT, hTd, hx0, hkernel, hDelta, hdelta, hchi, hbeta,
      hqueries, hsteps, hcompletedValue, hcompletedGradient⟩
  have hpOne : 1 ≤ p := by linarith
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hDeltaPos : 0 < base.Delta := by rw [hDelta]; positivity
  have hdeltaPos : 0 < base.delta := by rw [hdelta]; positivity
  have hchiPos : 0 < base.chi := by rw [hchi]; positivity
  have hkernelFull := hkernel
  obtain ⟨hMpos, -, -, -, -, -, -, -, -, -, -, -, hsmooth, -, -⟩ := hkernel
  have hbetaPos : 0 < base.beta := by rw [hbeta]; positivity
  have hlast : T - 1 < T := by omega
  let shortSteps : ∀ s < T,
      (base.xi s = 1 ∨ base.xi s = -1) ∧ ResistingMaximumAt base s :=
    fun s hs => ⟨(hsteps s hs).2.2.2.1, (hsteps s hs).2.2.2.2.2.1⟩
  have hpartialLast := partialH_convex_oneLipschitz base hpOne hlast shortSteps
    (hsteps (T - 1) hlast).2.2.2.2.2.2.1
  have hsmoothLast := hsmooth base.chi hchiPos (base.partialH (T - 1))
    hpartialLast.1 hpartialLast.2
  have hcoercive : IsCoerciveLp p data.completedOracle.value := by
    intro B
    let radius : ℝ := max 0 (B / base.beta + 3 / 2 + base.chi)
    refine ⟨radius, le_max_left _ _, ?_⟩
    intro x hx
    have hradius : B / base.beta + 3 / 2 + base.chi ≤ lpNorm p x :=
      (le_max_right _ _).trans hx
    have hHlower := le_max_right
      (base.partialG (T - 1) x / 2) (lpNorm p x - 3 / 2)
    have hsmoothLower := (hsmoothLast.2.1 x).1
    have hdiv : B / base.beta ≤
        (base.kernel.smooth base.chi (base.partialH (T - 1))).value x := by
      have hHformula := (hsteps (T - 1) hlast).2.2.2.2.2.2.1 x
      rw [hHformula] at hsmoothLower
      linarith
    have hscaled : B ≤ base.beta *
        (base.kernel.smooth base.chi (base.partialH (T - 1))).value x := by
      have := (div_le_iff₀ hbetaPos).mp hdiv
      nlinarith
    rw [hcompletedValue]
    exact hscaled
  have hcontinuous : Continuous data.completedOracle.value :=
    continuous_iff_continuousAt.mpr fun x => (hobjectiveGradient x).1.continuousAt
  obtain ⟨minimizer, hminimizer⟩ :=
    exists_global_minimizer_of_coercive_lp hpOne hcontinuous hcoercive
  refine ⟨hcoercive, minimizer, hminimizer, ?_⟩
  intro t ht
  have hcompletionFull : LowerCompletionAssumptions base := by
    exact ⟨hp', hd, hT, hTd, hx0, hkernelFull, hDelta, hdelta, hchi, hbeta,
      hqueries, hsteps, hcompletedValue, hcompletedGradient⟩
  have hObs := V7.aboveLowerExactPairCompletion p hp d T base
    hcompletionFull t ht
  have hqueryValue := congrArg O3.Observation.value hObs
  change data.completedOracle.value (base.queries t) =
    (base.partialOracle t).value (base.queries t) at hqueryValue
  have hpartialT := partialH_convex_oneLipschitz base hpOne ht shortSteps
    (hsteps t ht).2.2.2.2.2.2.1
  have hsmoothT := hsmooth base.chi hchiPos (base.partialH t)
    hpartialT.1 hpartialT.2
  have hHquery := partialH_query_lower base ht
    ⟨(hsteps t ht).2.2.2.1, (hsteps t ht).2.2.2.2.1,
      (hsteps t ht).2.2.2.2.2.1, (hsteps t ht).2.2.2.2.2.2.1⟩
  have hqueryLower : base.beta * (-(t : ℝ) * base.delta / 2 - base.chi) ≤
      data.completedOracle.value (base.queries t) := by
    have happ := (hsmoothT.2.1 (base.queries t)).1
    have hraw : -(t : ℝ) * base.delta / 2 - base.chi ≤
        (base.kernel.smooth base.chi (base.partialH t)).value
          (base.queries t) := by
      linarith
    have hscaled := mul_le_mul_of_nonneg_left hraw hbetaPos.le
    rw [← (hsteps t ht).2.2.2.2.2.2.2.1, ← hqueryValue] at hscaled
    exact hscaled
  have hcandidateH := partialH_final_adversarialPoint_le base (by linarith)
    hT hdeltaPos hDelta (fun s hs =>
      ⟨(hsteps s hs).1, (hsteps s hs).2.2.2.1,
        (hsteps s hs).2.2.2.2.2.1, (hsteps s hs).2.2.2.2.2.2.1⟩)
  have hcandidateValue : data.completedOracle.value (adversarialPoint base) ≤
      -base.beta * base.Delta / 2 := by
    have happ := (hsmoothLast.2.1 (adversarialPoint base)).2
    rw [hcompletedValue]
    nlinarith [mul_le_mul_of_nonneg_left
      (happ.trans hcandidateH) hbetaPos.le]
  have hminUpper := (hminimizer (adversarialPoint base)).trans hcandidateValue
  have htcast : (t : ℝ) + 1 ≤ (T : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.2 ht)
  have htdelta : ((t : ℝ) + 1) * base.delta ≤ (T : ℝ) * base.delta :=
    mul_le_mul_of_nonneg_right htcast hdeltaPos.le
  have hTdelta : (T : ℝ) * base.delta = base.Delta / 2 := by
    rw [hdelta]
    field_simp [hTreal.ne']
    ring
  have hquarter : base.Delta / 4 ≤
      base.Delta / 2 - (t : ℝ) * base.delta / 2 - base.chi := by
    rw [hchi]
    nlinarith
  have hgapQuarter : base.beta * base.Delta / 4 ≤
      data.completedOracle.value (base.queries t) -
        data.completedOracle.value minimizer := by
    nlinarith [mul_le_mul_of_nonneg_left hquarter hbetaPos.le]
  rw [← lower_gap_constant_identity (p := p) (T := T) (M := base.kernel.Mpd)
    (Delta := base.Delta) (chi := base.chi) (delta := base.delta)
    (beta := base.beta) (by linarith) hT hMpos hDelta hdelta hchi hbeta]
  exact hgapQuarter
end _root_.V7
end V7.Stage5AboveTwoLowerS5A2Envelope
