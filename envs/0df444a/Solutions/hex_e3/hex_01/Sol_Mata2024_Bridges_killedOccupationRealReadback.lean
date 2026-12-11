-- Prove2me | solution 1 for Mata2024.Bridges.killedOccupationRealReadback
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:15:25.892745+00:00
-- url     : https://prove2.me/submissions/dcdf1163-17cb-42ea-ac49-38e610869641

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_8d.hex_e8.Thm_Mata2024_Bridges_killedOccupationMeasureReadback
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false


private theorem agreeIte {B : Type} {p q : Prop} {d : Decidable p} {e : Decidable q}
    (h : p ↔ q) (x y : B) : @ite B p d x y = @ite B q e x y := by
  by_cases hp : p
  · rw [if_pos hp,if_pos (h.mp hp)]
  · rw [if_neg hp,if_neg (h.not.mp hp)]

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Measurable (fun p : ℝ≥0×Ω => X p.1 p.2))
    (q C : ℝ) (hq : 0<q) (hC : 0≤C) (T : Ω→WithTop ℝ≥0) (hT : Measurable (fun ω => (T ω:ℝ≥0∞)))
    (U : Measure ℝ) [IsFiniteMeasure U]
    (hU : ∀ B : Set ℝ, MeasurableSet B →
      U B=∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(s:ℝ)))*
        P {ω | (s:WithTop ℝ≥0)<T ω ∧ X s ω∈B} ∂positiveTimeLebesgue)
    (H : ℝ→ℝ) (hH : Measurable H) (hHB : ∀ x, ‖H x‖≤C) :
    (∫ ω, ∫ t in Ici (0:ℝ),
      if (Real.toNNReal t:WithTop ℝ≥0) < T ω
      then Real.exp (-q*t)*H (X (Real.toNNReal t) ω) else 0
      ∂(volume : Measure ℝ) ∂P) = ∫ y,H y ∂U := by
  let m := (volume : Measure ℝ).restrict (Ici 0)
  let f (z : Ω×ℝ) : ℝ :=
    if (z.2.toNNReal:ℝ≥0∞)<(T z.1:ℝ≥0∞) then Real.exp (-q*z.2)*H (X z.2.toNNReal z.1) else 0
  have hf : Measurable f :=
    Measurable.ite (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal)
      (hT.comp measurable_fst)) (by
        have h := hH.comp (hX.comp (measurable_snd.real_toNNReal.prodMk measurable_fst))
        exact (by fun_prop : Measurable (fun z : Ω×ℝ => Real.exp (-q*z.2))).mul h) measurable_const
  have hI : Integrable f (P.prod m) := by
    have H0 : Integrable (fun t : ℝ => Real.exp (-q*t)) m :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0)
    refine ((H0.mul_const C).comp_snd P).mono' hf.aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro z
    unfold f
    split_ifs
    · rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hHB _) (Real.exp_pos _).le
    · rw [norm_zero]
      exact mul_nonneg (Real.exp_pos _).le hC
  have hPoint (s : ℝ) : ∀ z : Ω×ℝ,
      ENNReal.ofReal (s*f z)=if (z.2.toNNReal:ℝ≥0∞)<(T z.1:ℝ≥0∞)
        then ENNReal.ofReal (Real.exp (-q*z.2))*ENNReal.ofReal (s*H (X z.2.toNNReal z.1)) else 0 := by
    intro z
    unfold f
    split_ifs
    · rw [mul_left_comm,ENNReal.ofReal_mul (Real.exp_pos _).le]
    · simp
  have hMeasure (s : ℝ) : (∫⁻ z,ENNReal.ofReal (s*f z) ∂P.prod m)
      =∫⁻ y,ENNReal.ofReal (s*H y) ∂U := by
    rw [lintegral_prod _ (hf.const_mul s).ennreal_ofReal.aemeasurable]
    have K := Mata2024.Bridges.killedOccupationMeasureReadback P X hX q T hT U hU
      (fun y => ENNReal.ofReal (s*H y)) (hH.const_mul s).ennreal_ofReal
    refine Eq.trans ?_ K
    apply lintegral_congr_ae
    apply Eventually.of_forall
    intro ω
    apply lintegral_congr_ae
    apply Eventually.of_forall
    intro t
    change ENNReal.ofReal (s*f (ω,t)) = _
    rw [hPoint s (ω,t)]
    exact agreeIte Iff.rfl _ _
  have E : (∫ ω, ∫ t in Ici (0:ℝ),
      if (Real.toNNReal t:WithTop ℝ≥0) < T ω then Real.exp (-q*t)*H (X (Real.toNNReal t) ω) else 0
      ∂volume ∂P) = ∫ z,f z ∂P.prod m := by
    rw [integral_prod _ hI]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    change (if (t.toNNReal:WithTop ℝ≥0)<T ω then _ else 0) = f (ω,t)
    apply agreeIte Iff.rfl
  rw [E]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI]
  have hIU : Integrable H U := Integrable.of_bound hH.aestronglyMeasurable C (Eventually.of_forall hHB)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hIU]
  have hP := hMeasure 1
  have hN := hMeasure (-1)
  simp only [one_mul] at hP
  simp only [neg_one_mul] at hN
  rw [hP,hN]
