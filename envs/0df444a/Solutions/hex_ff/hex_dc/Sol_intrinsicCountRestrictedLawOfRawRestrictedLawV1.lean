-- Prove2me | solution 1 for intrinsicCountRestrictedLawOfRawRestrictedLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:02:38.174973+00:00
-- url     : https://prove2.me/submissions/d3845280-4375-47d8-b411-e88008fa21f4

import Theorems.hex_39.hex_62.Thm_intrinsicJumpCountProfilesTransferOfEqualRawPathLawV1
import Theorems.hex_da.hex_2f.Thm_intrinsicJumpCountAEMeasurableAllPathsV1
import Mathlib.Probability.Independence.Integration
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (U : Ω → NNReal → ℝ) (hU : Measurable U)
    (valid : (NNReal → ℝ) → Prop) (v₀ : Subtype valid)
    (hRight : ∀ f, valid f → ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ f, valid f → ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)))
    (hZero : ∀ f, valid f → Function.leftLim f 0 = f 0)
    (hV : ∀ᵐ w ∂P, valid (U w))
    (A : Set Ω) (hA : MeasurableSet A)
    (hFuture : (P.restrict A).map U = P A • P.map U)
    (C : Set (ℝ × ℝ)) (hC : MeasurableSet C) :
    let K (w : Ω) := Kyprianou.Ch04.pathJumpMeasure
      (fun t v => U v t) (fun t v => Function.leftLim (U v) t) w C
    (P.restrict A).map K = P A • P.map K := by
  dsimp only
  let K (w : Ω) := Kyprianou.Ch04.pathJumpMeasure
    (fun t v => U v t) (fun t v => Function.leftLim (U v) t) w C
  have hV' : ∀ᵐ w ∂ (P A • P), valid (U w) := Measure.ae_smul_measure hV (P A)
  have hLaw : (P.restrict A).map U = (P A • P).map U := by
    rw [Measure.map_smul, hFuture]
  have h := intrinsicJumpCountProfilesTransferOfEqualRawPathLawV1
    (P.restrict A) (P A • P) valid v₀ hRight hLeft hZero U U hU hU
    (ae_restrict_of_ae hV) hV' hLaw (fun _ : Unit => C) (fun _ => hC)
  change (P.restrict A).map (fun w (_ : Unit) => K w) =
    (P A • P).map (fun w (_ : Unit) => K w) at h
  ext S hS
  have hEval : Measurable (fun f : Unit → ENNReal => f ()) := measurable_pi_apply ()
  have hpre (M : Measure Ω) (hK : AEMeasurable K M) :
      (M.map (fun w (_ : Unit) => K w)) ((fun f : Unit → ENNReal => f ()) ⁻¹' S) = (M.map K) S := by
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_pi_lambda _ (fun _ => hK)) (hS.preimage hEval),
      Measure.map_apply_of_aemeasurable hK hS]
    rfl
  have hAEM : AEMeasurable K P := by
    let Vp : Subtype valid := v₀
    classical
    obtain ⟨G,hG,hmG,hVG⟩ := hV.exists_measurable_mem
    let U' (w : Ω) : NNReal → ℝ := if w ∈ G then U w else Vp.val
    have hU' : Measurable U' := Measurable.ite hmG hU measurable_const
    have hvU' (w : Ω) : valid (U' w) := by
      by_cases hw : w ∈ G
      · simpa [U',hw] using hVG w hw
      · simpa [U',hw] using Vp.property
    have hm' (t : NNReal) : Measurable (fun w => U' w t) := (measurable_pi_apply t).comp hU'
    have hm0 : Measurable (fun w => Function.leftLim (U' w) 0) := by
      have he : (fun w => Function.leftLim (U' w) 0) = fun w => U' w 0 := funext
        (fun w => hZero (U' w) (hvU' w))
      rw [he]; exact hm' 0
    apply (intrinsicJumpCountAEMeasurableAllPathsV1 P (fun t w => U' w t)
      (fun t w => Function.leftLim (U' w) t) hm' hm0
        (fun w => hRight (U' w) (hvU' w)) (fun w => hLeft (U' w) (hvU' w)) C hC).congr
    let D (f : NNReal → ℝ) := Kyprianou.Ch04.pathJumpMeasure
      (fun t (_ : Unit) => f t) (fun t (_ : Unit) => Function.leftLim f t) () C
    change D ∘ U' =ᵐ[P] D ∘ U
    exact (show U' =ᵐ[P] U by filter_upwards [hG] with w hw; simp [U',hw]).fun_comp D
  have hAEMsmul : AEMeasurable K (P A • P) := by
    exact ⟨hAEM.mk K,hAEM.measurable_mk,Measure.ae_smul_measure hAEM.ae_eq_mk (P A)⟩
  have hv := congrArg (fun M : Measure (Unit → ENNReal) => M ((fun f : Unit → ENNReal => f ()) ⁻¹' S)) h
  rw [hpre (P.restrict A) hAEM.restrict, hpre (P A • P) hAEMsmul, Measure.map_smul] at hv
  exact hv

