-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.kestenIndependentPositiveNegativeDomination
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:44:04.154121+00:00
-- url     : https://prove2.me/submissions/fee50893-6933-4afe-b372-c0147ac4c3ee

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Theorems.hex_a6.hex_01.Thm_Kyprianou_Ch07_Bridges_kestenPathwiseNormaliser
import Theorems.hex_33.hex_5d.Thm_Kyprianou_Ch07_Bridges_kestenIndependentNormaliserTailSummable
import Theorems.hex_dc.hex_ba.Thm_Kyprianou_Ch07_Bridges_fellerNonnegativeIIDNormalisedStrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

private theorem down_from_quarter (s t a : Nat → Real)
    (hpos : ∀ n, 0 < a n)
    (hs : Tendsto (fun n => s n/(n:Real)) atTop atTop)
    (ht : Tendsto (fun n => t n/a n) atTop (nhds 0))
    (ha : ∀ᶠ n : Nat in atTop, a n ≤ 2*s n) :
    Tendsto (fun n => (t n-s n)/(n:Real)) atTop atBot := by
  have hq : ∀ᶠ n in atTop, t n/a n ≤ 1/4 :=
    (ht.eventually (gt_mem_nhds (show (0:Real)<1/4 by norm_num))).mono fun _ hn => hn.le
  have hneg : Tendsto (fun n : Nat => (-1/2:Real)*(s n/(n:Real))) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (show (-1/2 : Real) < 0 by norm_num) hs
  have hle : ∀ᶠ n : Nat in atTop, (t n-s n)/(n:Real) ≤ (-1/2:Real)*(s n/(n:Real)) := by
    filter_upwards [hq,ha] with n hi hj
    have htemp : t n ≤ a n/4 := by
      have h := (div_le_iff₀ (hpos n)).mp hi
      linarith
    have huv : t n-s n ≤ (-1/2:Real)*s n := by linarith
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right huv (Nat.cast_nonneg n)
  exact tendsto_atBot_mono' atTop hle hneg


set_option maxHeartbeats 500000 in
private theorem nested_domination  {Omega Xi : Type} [MeasurableSpace Omega] [MeasurableSpace Xi]
    (P : Measure Omega) [IsProbabilityMeasure P] (Q : Measure Xi) [IsProbabilityMeasure Q]
    (Z : Nat → Omega → Real) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hId : ∀ i, P.map (Z i) = P.map (Z 0))
    (hnon : ∀ i w, 0 ≤ Z i w)
    (hdiv : ∀ᵐ w ∂P, Tendsto (fun n : Nat => (∑ i ∈ Finset.range n,Z i w)/(n:Real)) atTop atTop)
    (W : Nat → Xi → Real) (hW : ∀ i, Measurable (W i))
    (hWi : iIndepFun W Q) (hWid : ∀ i, Q.map (W i) = Q.map (W 0))
    (hWnon : ∀ i v, 0 ≤ W i v)
    (a : Nat → Omega → Real) (haPos : ∀ n w, 0 < a n w)
    (haMono : ∀ w, Monotone (fun n => a n w))
    (hrMono : ∀ w, Monotone (fun n => a n w/((n:Real)+1)))
    (haLimit : ∀ᵐ w ∂P, Tendsto (fun n => a n w) atTop atTop ∧
      Tendsto (fun n => a n w/((n:Real)+1)) atTop atTop ∧
      ∀ᶠ n : Nat in atTop, a n w ≤ 2*(∑ i ∈ Finset.range n,Z i w))
    (hcond : ∀ᵐ w ∂P, (∑' n : Nat,Q {v | a n w < W n v}) < ⊤) :
    ∀ᵐ w ∂P, ∀ᵐ v ∂Q, Tendsto (fun n : Nat =>
      ((∑ i ∈ Finset.range n,W i v) - (∑ i ∈ Finset.range n,Z i w))/(n:Real)) atTop atBot := by
  let S (n : Nat) (w : Omega) := ∑ i ∈ Finset.range n,Z i w
  let T (n : Nat) (v : Xi) := ∑ i ∈ Finset.range n,W i v
  change ∀ᵐ w ∂ P, ∀ᵐ v ∂ Q, Tendsto (fun n => (T n v-S n w)/(n:Real)) atTop atBot
  filter_upwards [hdiv,haLimit,hcond] with w hwd hwA hwT
  obtain ⟨hat,har,hab⟩ := hwA
  have hF : ∀ᵐ v ∂ Q, Tendsto (fun n : Nat => T n v/a n w) atTop (nhds (0:Real)) :=
    Kyprianou.Ch07.Bridges.fellerNonnegativeIIDNormalisedStrongLaw
      Q W hW hWi hWid hWnon (fun n => a n w) (fun n => haPos n w)
      (haMono w) (hrMono w) hat har hwT
  filter_upwards [hF] with v hv
  exact down_from_quarter (fun n => S n w) (fun n => T n v) (fun n => a n w)
    (fun n => haPos n w) hwd hv hab
theorem solution {Omega Xi : Type} [MeasurableSpace Omega] [MeasurableSpace Xi]
    (P : Measure Omega) [IsProbabilityMeasure P] (Q : Measure Xi) [IsProbabilityMeasure Q]
    (Z : Nat → Omega → Real) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hId : ∀ i, P.map (Z i) = P.map (Z 0))
    (hnon : ∀ i w, 0 ≤ Z i w)
    (hdiv : ∀ᵐ w ∂ P, Tendsto (fun n : Nat => (∑ i ∈ Finset.range n,Z i w)/(n:Real)) atTop atTop)
    (W : Nat → Xi → Real) (hW : ∀ i, Measurable (W i))
    (hWi : iIndepFun W Q) (hWid : ∀ i, Q.map (W i) = Q.map (W 0))
    (hWnon : ∀ i v, 0 ≤ W i v)
    (hTail : (∑' n : Nat, (P.prod Q) {z | (∑ i ∈ Finset.range n,Z i z.1) < 4*W n z.2}) < ⊤) :
    ∀ᵐ z ∂ (P.prod Q), Tendsto (fun n : Nat =>
      ((∑ i ∈ Finset.range n,W i z.2) - (∑ i ∈ Finset.range n,Z i z.1))/(n:Real)) atTop atBot := by
  let S (n : Nat) (w : Omega) := ∑ i ∈ Finset.range n,Z i w
  let T (n : Nat) (v : Xi) := ∑ i ∈ Finset.range n,W i v
  let r (n : Nat) (w : Omega) := ⨅ j : Nat, S (n+j) w / ((n+j:Nat):Real)
  let a (n : Nat) (w : Omega) := ((n:Real)+1)*max 1 (r n w)
  obtain ⟨ham,hap,haMono,hrMono,haLim,hsmall⟩ :=
    Kyprianou.Ch07.Bridges.kestenPathwiseNormaliser P Z hm hnon hdiv
  change (∀ n, Measurable (a n)) at ham
  change (∀ n w, 0 < a n w) at hap
  change (∀ w, Monotone (fun n => a n w)) at haMono
  change (∀ w, Monotone (fun n => a n w/((n:Real)+1))) at hrMono
  change (∀ᵐ w ∂ P, Tendsto (fun n => a n w) atTop atTop ∧
    Tendsto (fun n => a n w/((n:Real)+1)) atTop atTop ∧
    ∀ᶠ n : Nat in atTop, a n w ≤ 2*S n w) at haLim
  change (∀ n w x, 0 < n → a n w < x →
    ∃ k : Nat, n ≤ k ∧ S k w/(k:Real) < x/(n:Real)) at hsmall
  have hcond : ∀ᵐ w ∂ P, (∑' n : Nat, Q {v | a n w < W n v}) < ⊤ :=
    Kyprianou.Ch07.Bridges.kestenIndependentNormaliserTailSummable
      P Q Z hm hi hId hnon W hW a ham hap hsmall hTail
  have hnested : ∀ᵐ w ∂ P, ∀ᵐ v ∂ Q, Tendsto (fun n : Nat =>
      (T n v-S n w)/(n:Real)) atTop atBot :=
    nested_domination P Q Z hm hi hId hnon hdiv W hW hWi hWid hWnon a hap haMono hrMono haLim hcond
  let C := {z : Omega×Xi | Tendsto (fun n : Nat => (T n z.2-S n z.1)/(n:Real)) atTop atBot}
  have hM (n : Nat) : Measurable (fun z : Omega × Xi => (T n z.2-S n z.1)/(n:Real)) := by
    exact (((Finset.measurable_fun_sum _ (fun i _ => hW i)).comp measurable_snd).sub
      ((Finset.measurable_fun_sum _ (fun i _ => hm i)).comp measurable_fst)).div_const _
  have hC : MeasurableSet C := measurableSet_tendsto atBot hM
  change ∀ᵐ z ∂ (P.prod Q), z ∈ C
  exact (Measure.ae_prod_mem_iff_ae_ae_mem hC).2 hnested

