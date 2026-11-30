-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.continuousSignedEpochPairsFromUniqueExtremaV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:07:36.884629+00:00
-- url     : https://prove2.me/submissions/e142adcf-bd4d-4df4-a03a-a1f510b383ae

import Theorems.hex_3d.hex_2c.Thm_Kyprianou_Ch06_Bridges_geometricLevyGridSignedEpochPairsV2
import Theorems.hex_f3.hex_7e.Thm_Kyprianou_Ch06_Bridges_strictGridJointEpochHeightLimitV2
import Theorems.hex_4a.hex_be.Thm_Kyprianou_Ch06_Bridges_finiteWalkGridExtremaAttainedV2
import Theorems.hex_6f.hex_de.Thm_Kyprianou_Ch06_Bridges_epochHeightIndependenceOfAELimitsV2
import Theorems.hex_f0.hex_e5.Thm_Kyprianou_Ch02_identDistribPairOfAELimitsV1
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Discrete signed-factor independence and reversal pass to the actual
continuous epoch-height laws at paths with unique completed extrema. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (e g u : Omega → NNReal) (he : Measurable e)
    (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (hgeom : ∀ᵐ w ∂P,
      0 < e w ∧ g w ≤ e w ∧
      BddAbove ((fun t => X t w) '' Icc 0 (e w)) ∧
      BddAbove ((fun t => -X t w) '' Icc 0 (e w)) ∧
      (∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t) ∧
      ContinuousWithinAt (fun r => X r w) (Iio (e w)) (e w) ∧
      (∀ r : NNReal, r ≤ e w →
        (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e w ∧
          |(v : Real)-(r : Real)| < eps ∧
          sSup ((fun t => X t w) '' Icc 0 (e w))-eps < X v w) → r = g w) ∧
      (∀ r : NNReal, r ≤ e w →
        (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e w ∧
          |(v : Real)-(r : Real)| < eps ∧
          sSup ((fun t => -X t w) '' Icc 0 (e w))-eps < -X v w) → r = u w)) :
    let high := fun w => sSup ((fun t => X t w) '' Icc 0 (e w))
    let low := fun w => -sSup ((fun t => -X t w) '' Icc 0 (e w))
    let pos := fun w => ((g w : Real),high w)
    let neg := fun w => (((e w-g w : NNReal) : Real), X (e w) w-high w)
    let rev := fun w => ((u w : Real),low w)
    AEMeasurable pos P ∧ AEMeasurable neg P ∧ AEMeasurable rev P ∧
      IndepFun pos neg P ∧ IdentDistrib neg rev P P := by
  dsimp only
  let d (n : Nat) : NNReal := 1 / ((n+1 : Nat) : NNReal)
  have hd (n : Nat) : 0 < d n := by dsimp [d]; positivity
  have hdl : Tendsto d atTop (𝓝 0) := by
    simpa [d] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := NNReal)
  let S (n k : Nat) := X ((k : NNReal)*d n)
  let N (n : Nat) (w : Omega) := Nat.ceil ((e w : Real)/(d n : Real))-1
  let H (n : Nat) (w : Omega) := sSup ((fun k : Nat => S n k w) '' {k | k ≤ N n w})
  let L (n : Nat) (w : Omega) := sInf ((fun k : Nat => S n k w) '' {k | k ≤ N n w})
  let G (n : Nat) (w : Omega) := sSup {k : Nat | k ≤ N n w ∧ S n k w = H n w}
  let D (n : Nat) (w : Omega) := sInf {k : Nat | k ≤ N n w ∧ S n k w = L n w}
  let U (n : Nat) (w : Omega) := ((G n w : Real)*(d n : Real),S n (G n w) w)
  let V (n : Nat) (w : Omega) := (((N n w-G n w : Nat) : Real)*(d n : Real),
    S n (N n w) w-S n (G n w) w)
  let W (n : Nat) (w : Omega) := ((D n w : Real)*(d n : Real),S n (D n w) w)
  have hdisc (n : Nat) : Measurable (U n) ∧ Measurable (V n) ∧ Measurable (W n) ∧
      IndepFun (U n) (V n) P ∧ Measure.map (V n) P = Measure.map (W n) P :=
    Bridges.geometricLevyGridSignedEpochPairsV2 P X hX e he p hp (d n) (hd n) hExp hind
  let high := fun w => sSup ((fun t => X t w) '' Icc 0 (e w))
  let low := fun w => -sSup ((fun t => -X t w) '' Icc 0 (e w))
  let pos := fun w => ((g w : Real),high w)
  let neg := fun w => (((e w-g w : NNReal) : Real),X (e w) w-high w)
  let rev := fun w => ((u w : Real),low w)
  have hlim : ∀ᵐ w ∂P,
      Tendsto (fun n => U n w) atTop (𝓝 (pos w)) ∧
      Tendsto (fun n => V n w) atTop (𝓝 (neg w)) ∧
      Tendsto (fun n => W n w) atTop (𝓝 (rev w)) := by
    filter_upwards [hgeom] with w hw
    rcases hw with ⟨hpos,hge,hb,hbn,hr,hl,hu,hun⟩
    have hfin (n : Nat) : G n w ≤ N n w ∧ S n (G n w) w = H n w ∧
        D n w ≤ N n w ∧ S n (D n w) w = L n w ∧
        ∀ k ≤ N n w, S n k w ≤ H n w ∧ L n w ≤ S n k w :=
      Bridges.finiteWalkGridExtremaAttainedV2 (fun k => S n k w) (N n w)
    have hm (n k : Nat) (hk : k ≤ N n w) : S n k w ≤ S n (G n w) w := by
      rw [(hfin n).2.1]
      exact ((hfin n).2.2.2.2 k hk).1
    have hmn (n k : Nat) (hk : k ≤ N n w) : -S n k w ≤ -S n (D n w) w := by
      rw [(hfin n).2.2.2.1]
      exact neg_le_neg ((hfin n).2.2.2.2 k hk).2
    obtain ⟨hG,hN⟩ := Bridges.strictGridJointEpochHeightLimitV2
      (fun t => X t w) (e w) (g w) hpos d hd hdl
      (fun n => G n w) (fun n => (hfin n).1) hm hb hr hl hu
    obtain ⟨hD,_⟩ := Bridges.strictGridJointEpochHeightLimitV2
      (fun t => -X t w) (e w) (u w) hpos d hd hdl
      (fun n => D n w) (fun n => (hfin n).2.2.1) hmn hbn
      (fun t => (hr t).neg) hl.neg hun
    have hGt := NNReal.continuous_coe.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hG)
    have hNt := NNReal.continuous_coe.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hN)
    have hDt := NNReal.continuous_coe.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hD)
    have hVt : Tendsto (fun n => ((N n w-G n w : Nat) : Real)*(d n : Real)) atTop
        (𝓝 (((e w-g w : NNReal) : Real))) := by
      have hh := hNt.sub hGt
      rw [NNReal.coe_sub hge]
      convert hh using 1
      funext n
      change ((N n w-G n w : Nat) : Real)*(d n : Real) =
        (N n w : Real)*(d n : Real)-(G n w : Real)*(d n : Real)
      rw [Nat.cast_sub (hfin n).1]
      ring
    refine ⟨?_,?_,?_⟩
    · exact hGt.prodMk_nhds (continuous_snd.continuousAt.tendsto.comp hG)
    · exact hVt.prodMk_nhds ((continuous_snd.continuousAt.tendsto.comp hN).sub (continuous_snd.continuousAt.tendsto.comp hG))
    · have hDs : Tendsto (fun n => -S n (D n w) w) atTop
          (𝓝 (sSup ((fun t => -X t w) '' Icc 0 (e w)))) :=
        continuous_snd.continuousAt.tendsto.comp hD
      have hDs' : Tendsto (fun n => S n (D n w) w) atTop (𝓝 (low w)) := by
        simpa only [neg_neg] using hDs.neg
      exact hDt.prodMk_nhds hDs'
  have hU := hlim.mono fun _ h => h.1
  have hV := hlim.mono fun _ h => h.2.1
  have hW := hlim.mono fun _ h => h.2.2
  have hUm (n : Nat) : AEMeasurable (U n) P := (hdisc n).1.aemeasurable
  have hVm (n : Nat) : AEMeasurable (V n) P := (hdisc n).2.1.aemeasurable
  have hWm (n : Nat) : AEMeasurable (W n) P := (hdisc n).2.2.1.aemeasurable
  refine ⟨aemeasurable_of_tendsto_metrizable_ae' hUm hU,
    aemeasurable_of_tendsto_metrizable_ae' hVm hV,
    aemeasurable_of_tendsto_metrizable_ae' hWm hW,
    Bridges.epochHeightIndependenceOfAELimitsV2 P U V pos neg hUm hVm
      (fun n => (hdisc n).2.2.2.1) hU hV,?_⟩
  exact Kyprianou.Ch02.identDistribPairOfAELimitsV1 P V W neg rev
    (fun n => ⟨hVm n,hWm n,(hdisc n).2.2.2.2⟩) hV hW
