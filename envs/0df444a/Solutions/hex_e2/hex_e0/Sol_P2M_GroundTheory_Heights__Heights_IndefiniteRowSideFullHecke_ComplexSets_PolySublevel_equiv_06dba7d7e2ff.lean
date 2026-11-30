-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_PolySublevel_equiv_06dba7d7e2ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:42:08.845753+00:00
-- url     : https://prove2.me/submissions/dd391827-5e70-4343-a39d-00f98dea0913

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsArea
import Definitions.hex_e4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_RingKrullDimQuotBotOne
import Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
import Theorems.hex_93.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_map_hausdorffMeasure_euclideanSpace_apply_84432e6112db
import Theorems.hex_18.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_nnreal_mul_ofReal_le_551834fd715b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial MeasureTheory Measure
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
namespace PolySublevel
theorem _root_.solution :
    GroundTheory.Heights₂.Heights.PolySublevel.Statement ↔ _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.PolySublevel.Statement := by
  constructor
  · intro h d Q hQ R hR
    set e := EuclideanSpace.equiv (Fin d) ℂ
    set K := ‖(e : EuclideanSpace ℂ (Fin d) →L[ℂ] (Fin d → ℂ))‖
    have hK : 0 ≤ K := norm_nonneg _
    obtain ⟨C, α, hC, hα, hb⟩ := h d Q hQ ((K + 1) * R) (by positivity)
    have hc := isAddLeftInvariant_eq_smul
      ((μH[((2 * d : ℕ) : ℝ)] : Measure (EuclideanSpace ℂ (Fin d))).map e)
      (volume : Measure (Fin d → ℂ))
    set c := addHaarScalarFactor
      ((μH[((2 * d : ℕ) : ℝ)] : Measure (EuclideanSpace ℂ (Fin d))).map e)
      (volume : Measure (Fin d → ℂ))
    refine ⟨((c : ℝ) + 1) * C, α, by positivity, hα, fun η hη hη1 => ?_⟩
    calc _ ≤ μH[((2 * d : ℕ) : ℝ)]
          (e ⁻¹' {x : Fin d → ℂ | x ∈ Metric.ball 0 ((K + 1) * R) ∧ ‖eval x Q‖ ≤ η}) := by
          apply measure_mono
          rintro x ⟨hx, hxη⟩
          refine ⟨?_, hxη⟩
          rw [mem_ball_zero_iff] at hx ⊢
          calc ‖e x‖ = ‖(e : EuclideanSpace ℂ (Fin d) →L[ℂ] (Fin d → ℂ)) x‖ := rfl
            _ ≤ K * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
            _ ≤ K * R := by gcongr
            _ < (K + 1) * R := by nlinarith
      _ = ((μH[((2 * d : ℕ) : ℝ)] : Measure (EuclideanSpace ℂ (Fin d))).map e)
          {x : Fin d → ℂ | x ∈ Metric.ball 0 ((K + 1) * R) ∧ ‖eval x Q‖ ≤ η} :=
          (map_hausdorffMeasure_euclideanSpace_apply d _).symm
      _ = (c : ENNReal) *
          volume {x : Fin d → ℂ | x ∈ Metric.ball 0 ((K + 1) * R) ∧ ‖eval x Q‖ ≤ η} := by
          rw [hc]; rfl
      _ ≤ (c : ENNReal) * ENNReal.ofReal (C * η ^ α) := by gcongr; exact hb η hη hη1
      _ ≤ _ := nnreal_mul_ofReal_le c C η α
  · intro h d Q hQ R hR
    set e := EuclideanSpace.equiv (Fin d) ℂ
    set K := ‖(e.symm : (Fin d → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin d))‖
    have hK : 0 ≤ K := norm_nonneg _
    obtain ⟨C, α, hC, hα, hb⟩ := h d Q hQ ((K + 1) * R) (by positivity)
    have hc := isAddLeftInvariant_eq_smul (volume : Measure (Fin d → ℂ))
      ((μH[((2 * d : ℕ) : ℝ)] : Measure (EuclideanSpace ℂ (Fin d))).map e)
    set c := addHaarScalarFactor (volume : Measure (Fin d → ℂ))
      ((μH[((2 * d : ℕ) : ℝ)] : Measure (EuclideanSpace ℂ (Fin d))).map e)
    refine ⟨((c : ℝ) + 1) * C, α, by positivity, hα, fun η hη hη1 => ?_⟩
    calc _ = (c : ENNReal) * ((μH[((2 * d : ℕ) : ℝ)] : Measure (EuclideanSpace ℂ (Fin d))).map e)
          {x : Fin d → ℂ | x ∈ Metric.ball 0 R ∧ ‖eval x Q‖ ≤ η} := by
          conv_lhs => rw [hc]
          rfl
      _ = (c : ENNReal) * μH[((2 * d : ℕ) : ℝ)]
          (e ⁻¹' {x : Fin d → ℂ | x ∈ Metric.ball 0 R ∧ ‖eval x Q‖ ≤ η}) := by
          rw [map_hausdorffMeasure_euclideanSpace_apply]
      _ ≤ (c : ENNReal) * μH[((2 * d : ℕ) : ℝ)]
          {x : EuclideanSpace ℂ (Fin d) | x ∈ Metric.ball 0 ((K + 1) * R) ∧
            ‖eval (fun i => x i) Q‖ ≤ η} := by
          gcongr
          rintro x ⟨hx, hxη⟩
          refine ⟨?_, hxη⟩
          rw [mem_ball_zero_iff] at hx ⊢
          calc ‖x‖ = ‖(e.symm : (Fin d → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin d)) (e x)‖ := by simp
            _ ≤ K * ‖e x‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ K * R := by gcongr
            _ < (K + 1) * R := by nlinarith
      _ ≤ (c : ENNReal) * ENNReal.ofReal (C * η ^ α) := by gcongr; exact hb η hη hη1
      _ ≤ _ := nnreal_mul_ofReal_le c C η α
end PolySublevel
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
