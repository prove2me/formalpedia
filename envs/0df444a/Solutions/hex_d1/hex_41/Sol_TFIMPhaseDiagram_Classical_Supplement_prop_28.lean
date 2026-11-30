-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.Supplement.prop_28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:06:23.454333+00:00
-- url     : https://prove2.me/submissions/65ae8e82-6635-47e0-9299-4fff06ab4311

import Theorems.hex_e3.hex_6e.Thm_TFIMPhaseDiagram_Classical_Supplement_prop_25
import Theorems.hex_2c.hex_94.Thm_TFIMPhaseDiagram_Classical_Supplement_lemma_27
import Theorems.hex_8a.hex_50.Thm_TFIMPhaseDiagram_Classical_Supplement_cumulant_const_subgrad

set_option autoImplicit false
open MeasureTheory Filter
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.Supplement.P28

lemma coe_const (r : ℝ) : ((constL2 r : CircleL2) : ℝ → ℝ) =ᵐ[circleVolume] fun _ => r :=
  MemLp.coeFn_toLp _

lemma cv_univ : circleVolume.real Set.univ = 1 := by
  unfold circleVolume; simp [Measure.real]

lemma inner_const (f : CircleL2) (r : ℝ) : inner ℝ f (constL2 r) = r * ∫ t, f t ∂circleVolume := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ((coe_const r).mono fun t ht => ?_)
  simp only [ht]; simp [mul_comm]

lemma normsq_const (r : ℝ) : ‖constL2 r‖ ^ 2 = r ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_const]
  have : ∫ t, (constL2 r : CircleL2) t ∂circleVolume = r := by
    rw [integral_congr_ae (coe_const r)]; simp [cv_univ]
  rw [this]; ring

lemma cramer_ge (η : ℝ) (x f : CircleL2) :
    ((inner ℝ f x - cumulant η f : ℝ) : EReal) ≤ cramerRate η x :=
  le_iSup (fun f : CircleL2 => ((inner ℝ f x - cumulant η f : ℝ) : EReal)) f

lemma unnorm_ge (b η : ℝ) (hb : 0 < b) (x : CircleL2) :
    ((-phi b η (b • x) : ℝ) : EReal) ≤ unnormalizedRate b η x := by
  unfold unnormalizedRate
  have h := cramer_ge η x (b • x)
  have e : -phi b η (b • x) = (inner ℝ (b • x) x - cumulant η (b • x)) - b / 2 * ‖x‖ ^ 2 := by
    unfold phi
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    field_simp; ring
  rw [e, EReal.coe_sub]
  exact EReal.sub_le_sub h le_rfl


lemma int_const (r : ℝ) : ∫ t, (constL2 r : CircleL2) t ∂circleVolume = r := by
  rw [integral_congr_ae (coe_const r)]; simp [cv_univ]

lemma cramer_const (b η : ℝ) (h : supercritical b η) (m : ℝ) (hm : IsMagnetization b η m) :
    cramerRate η (constL2 m) = ((b * m ^ 2 - cumulant η (constL2 (b * m)) : ℝ) : EReal) := by
  obtain ⟨hb, hη, -⟩ := h
  apply le_antisymm
  · apply iSup_le; intro f
    apply EReal.coe_le_coe_iff.2
    have hc := cumulant_const_subgrad η hη (b * m) f
    have hR := hm.2.2
    unfold radius at hR
    have hκ : b * m * Real.tanh (Real.sqrt (η ^ 2 + (b * m) ^ 2)) / Real.sqrt (η ^ 2 + (b * m) ^ 2) = m := by
      rw [mul_div_assoc, hR]; field_simp
    rw [hκ] at hc
    have hfi : Integrable (fun t => f t) circleVolume := (Lp.memLp f).integrable (by norm_num)
    rw [integral_sub hfi (integrable_const _)] at hc
    simp only [integral_const, cv_univ, smul_eq_mul, one_mul] at hc
    rw [inner_const]
    nlinarith
  · have := cramer_ge η (constL2 m) (constL2 (b * m))
    rw [inner_const, int_const] at this
    convert this using 2; ring

end TFIMPhaseDiagram.Classical.Supplement.P28

open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.Supplement
  TFIMPhaseDiagram.Classical.Supplement.P28 in
theorem solution (b η : ℝ) (h : supercritical b η) :
    rateMinimum b η = unnormalizedRate b η (constL2 (magnetization b η)) ∧
    unnormalizedRate b η (constL2 (magnetization b η)) =
      ((-phi b η (constL2 (b * magnetization b η)) : ℝ) : EReal) ∧
    HasNormLDP (tiltedAverageLaw b η) (cwRate b η) ∧
    (∀ x : CircleL2,
      ((phi b η (constL2 (b * magnetization b η)) - phi b η (b • x) : ℝ) : EReal) ≤ cwRate b η x ∧
      functionalGap b η * phaseDistanceSq (magnetization b η) x ≤
        phi b η (constL2 (b * magnetization b η)) - phi b η (b • x)) := by
  obtain ⟨hM, hfg, hgap⟩ := lemma_27 b η h
  obtain ⟨-, -, -, -, hLDP, -, -⟩ := prop_25 b η h
  have hb := h.1
  set m := magnetization b η
  have hU : unnormalizedRate b η (constL2 m) = ((-phi b η (constL2 (b * m)) : ℝ) : EReal) := by
    unfold unnormalizedRate
    rw [cramer_const b η h m hM, normsq_const, ← EReal.coe_sub]
    congr 1
    unfold phi; rw [normsq_const]; field_simp; ring
  have hphi : ∀ x : CircleL2, phi b η (b • x) ≤ phi b η (constL2 (b * m)) := by
    intro x
    have h1 := hgap x
    have h2 : 0 ≤ phaseDistanceSq m x := by unfold phaseDistanceSq; positivity
    nlinarith
  have hmin : rateMinimum b η = unnormalizedRate b η (constL2 m) := by
    apply le_antisymm (iInf_le _ _)
    apply le_iInf; intro x
    rw [hU]
    exact (EReal.coe_le_coe_iff.2 (neg_le_neg (hphi x))).trans (unnorm_ge b η hb x)
  refine ⟨hmin, hU, hLDP, fun x => ⟨?_, hgap x⟩⟩
  unfold cwRate
  rw [hmin, hU]
  have := EReal.sub_le_sub (unnorm_ge b η hb x) (le_refl ((-phi b η (constL2 (b * m)) : ℝ) : EReal))
  refine le_trans (le_of_eq ?_) this
  rw [← EReal.coe_sub]; congr 1; ring

