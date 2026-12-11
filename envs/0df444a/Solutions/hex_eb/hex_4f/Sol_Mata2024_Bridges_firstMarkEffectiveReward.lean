-- Prove2me | solution 1 for Mata2024.Bridges.firstMarkEffectiveReward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:15:01.372215+00:00
-- url     : https://prove2.me/submissions/f4e36a2d-81f1-4da6-bbab-a80da14db6fb

import Theorems.hex_c1.hex_32.Thm_Mata2024_Bridges_stoppedHeadAveraged
import Theorems.hex_c0.hex_60.Thm_Mata2024_Bridges_stoppedMarkTailAveraged
import Theorems.hex_20.hex_cc.Thm_Mata2024_Bridges_boundedStoppedPathIntegral
import Theorems.hex_a0.hex_17.Thm_Mata2024_Bridges_exponentialRealSurvival
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q r b e C D : ℝ) (hq : 0 < q) (hr : 0 < r) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (F : Ω×ℝ≥0→ℝ) (hF : Measurable F) (T : Ω→ℝ≥0∞) (hT : Measurable T)
    (f H : ℝ→ℝ) (hf : Measurable f) (hmH : Measurable H)
    (hB : ∀ z,‖f z‖≤C) (hBH : ∀ z,‖H z‖≤D) :
    let k (y : ℝ) := ∫ z,H (min b (y+e*z)) ∂μ
    let J (ω : Ω) (s : ℝ≥0∞) (g : ℝ→ℝ) (u : ℝ) := ∫ t in Ici (0:ℝ),
        if (t.toNNReal:ℝ≥0∞) < s then Real.exp (-u*t)*g (F (ω,t.toNNReal)) else 0
    let K (p : Ω×(ℝ×ℝ)) :=
      J p.1 (min (T p.1) (p.2.1.toNNReal:ℝ≥0∞)) f q +
      (if (p.2.1.toNNReal:ℝ≥0∞) ≤ T p.1 then
       Real.exp (-q*p.2.1)*H (min b (F (p.1,p.2.1.toNNReal)+e*p.2.2)) else 0)
    Measurable K ∧ Measurable k ∧ (∀ y, ‖k y‖ ≤ D) ∧
    (∫ p,K p ∂P.prod ((expMeasure r).prod μ)) =
      ∫ ω,J ω (T ω) (fun y => f y+r*k y) (q+r) ∂P := by
  dsimp only
  let k (y : ℝ) := ∫ z,H (min b (y+e*z)) ∂μ
  let J (ω : Ω) (s : ℝ≥0∞) (g : ℝ→ℝ) (u : ℝ) := ∫ t in Ici (0:ℝ),
    if (t.toNNReal:ℝ≥0∞) < s then Real.exp (-u*t)*g (F (ω,t.toNNReal)) else 0
  let ρ := expMeasure r
  letI : IsProbabilityMeasure ρ := isProbabilityMeasure_expMeasure hr
  let S := P.prod (ρ.prod μ)
  let A (p : Ω×(ℝ×ℝ)) := J p.1 (min (T p.1) (p.2.1.toNNReal:ℝ≥0∞)) f q
  let B (p : Ω×(ℝ×ℝ)) := if (p.2.1.toNNReal:ℝ≥0∞) ≤ T p.1 then
    Real.exp (-q*p.2.1)*H (min b (F (p.1,p.2.1.toNNReal)+e*p.2.2)) else 0
  have K : Measurable (fun p : ℝ×ℝ => H (min b (p.1+e*p.2))) :=
    hmH.comp (measurable_const.min (measurable_fst.add (measurable_snd.const_mul e)))
  have hmk : Measurable k := K.stronglyMeasurable.integral_prod_right'.measurable
  have hb (y : ℝ) : ‖k y‖≤D := by
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun z => H (min b (y+e*z))) (Eventually.of_forall fun z => hBH _))
  have hc : Measurable (fun p : Ω×(ℝ×ℝ) => p.2.1.toNNReal) :=
    (measurable_fst.comp measurable_snd).real_toNNReal
  have hM : Measurable (fun p : Ω×(ℝ×ℝ) => min (T p.1) (p.2.1.toNNReal:ℝ≥0∞)) :=
    (hT.comp measurable_fst).min (measurable_coe_nnreal_ennreal.comp hc)
  have hJ (u : ℝ) (g : ℝ→ℝ) (hg : Measurable g) :
      Measurable (fun p : Ω×ℝ≥0∞ => J p.1 p.2 g u) := by
    have Hm : Measurable (fun p : (Ω×ℝ≥0∞)×ℝ =>
        if (p.2.toNNReal:ℝ≥0∞) < p.1.2 then Real.exp (-u*p.2)*g (F (p.1.1,p.2.toNNReal)) else 0) :=
      Measurable.ite (measurableSet_lt
        (measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal)
        (measurable_snd.comp measurable_fst))
        (((measurable_snd.const_mul (-u)).exp).mul
          (hg.comp (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd.real_toNNReal))))
        measurable_const
    exact Hm.stronglyMeasurable.integral_prod_right'.measurable
  have hA : Measurable A := (hJ q f hf).comp (measurable_fst.prodMk hM)
  have hB' : Measurable B := Measurable.ite
    (measurableSet_le (measurable_coe_nnreal_ennreal.comp hc) (hT.comp measurable_fst))
    ((((measurable_fst.comp measurable_snd).const_mul (-q)).exp).mul
      (hmH.comp (measurable_const.min
        ((hF.comp (measurable_fst.prodMk hc)).add ((measurable_snd.comp measurable_snd).const_mul e)))))
    measurable_const
  have hBound (ω : Ω) (s : ℝ≥0∞) (g : ℝ→ℝ) (hg : Measurable g)
      (u L : ℝ) (hu : 0 < u) (hL : 0 ≤ L) (hBg : ∀ y,‖g y‖≤L) :=
    Mata2024.Bridges.boundedStoppedPathIntegral u L hu hL (fun t => g (F (ω,t)))
      (hg.comp (hF.comp (measurable_const.prodMk measurable_id))) (fun t => hBg _) s
  have hIA : Integrable A S := Integrable.of_bound hA.aestronglyMeasurable (C/q)
    (Eventually.of_forall fun p => (hBound p.1 _ f hf q C hq hC hB).2)
  have hIB : Integrable B S := by
    refine Integrable.of_bound hB'.aestronglyMeasurable D ?_
    have hpos : ∀ᵐ p ∂S,(0:ℝ)≤(p : Ω×(ℝ×ℝ)).2.1 :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
        ((Mata2024.Bridges.exponentialRealSurvival r hr).2.mono fun _ h => h.le))
    filter_upwards [hpos] with p hp
    dsimp only [B]
    split_ifs
    · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) hp))
        (hBH _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simpa only [norm_zero] using hD
  refine ⟨hA.add hB',hmk,hb,?_⟩
  change (∫ p,A p+B p ∂S)=_
  rw [integral_add hIA hIB]
  have EA := Mata2024.Bridges.stoppedHeadAveraged P μ q r C hq hr hC
    (fun p => f (F p)) (hf.comp hF) (fun p => hB _) T hT
  have EB := Mata2024.Bridges.stoppedMarkTailAveraged P μ q r b e D hq hr hD F hF T hT H hmH hBH
  change (∫ p,A p ∂S) = ∫ ω,J ω (T ω) f (q+r) ∂P at EA
  change (∫ p,B p ∂S) = r*(∫ ω,J ω (T ω) k (q+r) ∂P) at EB
  rw [EA,EB,← integral_const_mul]
  have hu := add_pos hq hr
  have Ii (g : ℝ→ℝ) (hg : Measurable g) (L : ℝ) (hL : 0≤L) (hBg : ∀ y,‖g y‖≤L) :
      Integrable (fun ω => J ω (T ω) g (q+r)) P :=
    Integrable.of_bound ((hJ (q+r) g hg).comp (measurable_id.prodMk hT)).aestronglyMeasurable
      (L/(q+r)) (Eventually.of_forall fun ω => (hBound ω (T ω) g hg (q+r) L hu hL hBg).2)
  rw [← integral_add (Ii f hf C hC hB) ((Ii k hmk D hD hb).const_mul r)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  have I := (hBound ω (T ω) f hf (q+r) C hu hC hB).1
  have II := (hBound ω (T ω) k hmk (q+r) D hu hD hb).1
  dsimp only [J]
  rw [← integral_const_mul,← integral_add I (II.const_mul r)]
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  dsimp only
  split_ifs <;> ring
