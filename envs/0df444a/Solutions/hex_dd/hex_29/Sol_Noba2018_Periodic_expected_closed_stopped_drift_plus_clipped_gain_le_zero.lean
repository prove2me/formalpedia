-- Prove2me | solution 1 for Noba2018.Periodic.expected_closed_stopped_drift_plus_clipped_gain_le_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:47:35.071553+00:00
-- url     : https://prove2.me/submissions/b513c44b-e60e-41f9-92a4-11bd89948f07

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model


open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem intervention_continuousOn_nonnegative (f : ℝ → ℝ) (hf : Continuous f) :
    ContinuousOn (intervention f) (Ici 0) := by
  let G := fun (x p : ℝ) => p*x+f (x-p*x)-f x
  have hG : Continuous (Function.uncurry G) := by
    change Continuous (fun q : ℝ × ℝ => q.2*q.1+f (q.1-q.2*q.1)-f q.1)
    exact ((continuous_snd.mul continuous_fst).add
      (hf.comp (continuous_fst.sub (continuous_snd.mul continuous_fst)))).sub (hf.comp continuous_fst)
  have hc := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).continuous_sSup (f := G) hG
  apply hc.continuousOn.congr
  intro x hx
  unfold intervention
  congr 1
  ext v
  constructor
  · rintro ⟨l,hl,rfl⟩
    change 0 ≤ x at hx
    by_cases h : x = 0
    · have hL : l = 0 := le_antisymm (h ▸ hl.2) hl.1
      subst x
      subst l
      exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [G]⟩
    · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
      refine ⟨l/x,⟨div_nonneg hl.1 hp.le,(div_le_one hp).2 hl.2⟩,?_⟩
      simp only [G,div_mul_cancel₀ _ h]
  · rintro ⟨p,hp,rfl⟩
    refine ⟨p*x,⟨mul_nonneg hp.1 hx,?_⟩,rfl⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp.2 hx

private theorem clipped_intervention_gain_bound (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0))
    (z v : ℝ) (hz : 0 ≤ z) :
    let l := min (max 0 v) (max 0 z)
    0 ≤ intervention f z ∧ l + f (z-l) - f z ≤ intervention f z := by
  dsimp only
  let g := fun l : ℝ => l + f (z-l) - f z
  have hg : ContinuousOn g (Icc 0 z) := by
    refine (continuousOn_id.add (hf.comp (continuous_const.sub continuous_id).continuousOn ?_)).sub continuousOn_const
    intro l hl
    exact sub_nonneg.mpr hl.2
  have hb : BddAbove {y : ℝ | ∃ l ∈ Icc (0 : ℝ) z, y = l + f (z-l) - f z} := by
    have hc := (isCompact_Icc : IsCompact (Icc (0 : ℝ) z)).image_of_continuousOn hg
    have hi : g '' Icc 0 z = {y : ℝ | ∃ l ∈ Icc (0 : ℝ) z, y = l + f (z-l) - f z} := by
      ext y
      simp only [mem_image,mem_ofPred_eq]
      exact exists_congr fun l => and_congr_right fun _ => eq_comm
    exact hi ▸ hc.bddAbove
  constructor
  · exact le_csSup hb ⟨0,⟨le_rfl,hz⟩,by ring_nf⟩
  · exact le_csSup hb
      ⟨min (max 0 v) (max 0 z),⟨le_min (le_max_left _ _) (le_max_left _ _),
        (min_le_right _ _).trans_eq (max_eq_right hz)⟩,rfl⟩

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure (ℝ≥0×Ω)) [IsFiniteMeasure μ]
    (θ : Ω → ℝ≥0) (V A : ℝ≥0 → Ω → ℝ)
    (q r R : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (f G : ℝ → ℝ) (hf : Continuous f) (hG : ContinuousOn G (Icc 0 R))
    (hfB : ∀ᵐ p ∂μ, p.1 ≤ θ p.2 → V p.1 p.2 ∈ Icc 0 R)
    (hHJB : ∀ x ∈ Icc 0 R, G x+r*intervention f x ≤ 0)
    (hDm : AEStronglyMeasurable (fun p : ℝ≥0×Ω =>
      if p.1 ≤ θ p.2 then Real.exp (-q*(p.1 : ℝ))*G (V p.1 p.2) else 0) μ)
    (hBm : AEStronglyMeasurable (fun p : ℝ≥0×Ω =>
      let z := V p.1 p.2
      let l := min (max 0 (A p.1 p.2)) (max 0 z)
      if p.1 ≤ θ p.2 then max 0 (Real.exp (-q*(p.1 : ℝ))*(l+f (z-l)-f z)) else 0) μ) :
    let D := fun p : ℝ≥0×Ω => if p.1 ≤ θ p.2 then Real.exp (-q*(p.1 : ℝ))*G (V p.1 p.2) else 0
    let B := fun p : ℝ≥0×Ω =>
      let z := V p.1 p.2
      let l := min (max 0 (A p.1 p.2)) (max 0 z)
      if p.1 ≤ θ p.2 then max 0 (Real.exp (-q*(p.1 : ℝ))*(l+f (z-l)-f z)) else 0
    Integrable D μ ∧ Integrable B μ ∧ (∀ᵐ p ∂μ, 0 ≤ B p) ∧
      (∫ p, D p ∂μ)+r*(∫ p, B p ∂μ) ≤ 0 := by
  dsimp only
  let E := fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))
  let D := fun p : ℝ≥0×Ω => if p.1 ≤ θ p.2 then E p.1*G (V p.1 p.2) else 0
  let B := fun p : ℝ≥0×Ω =>
    let z := V p.1 p.2
    let l := min (max 0 (A p.1 p.2)) (max 0 z)
    if p.1 ≤ θ p.2 then max 0 (E p.1*(l+f (z-l)-f z)) else 0
  have hB0 (p : ℝ≥0×Ω) : 0 ≤ B p := by
    dsimp [B]
    split <;> simp only [le_max_left,le_refl]
  have hE (t : ℝ≥0) : ‖E t‖ ≤ 1 := by
    unfold E
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) t.2
  obtain ⟨K,hK⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) R)).exists_bound_of_continuousOn hG
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) R)).exists_bound_of_continuousOn
    ((intervention_continuousOn_nonnegative f hf).mono (fun x hx => hx.1))
  have hDInt : Integrable D μ := by
    refine Integrable.of_bound hDm (max K 0) ?_
    filter_upwards [hfB] with p hp
    by_cases h : p.1 ≤ θ p.2
    · simp only [D,if_pos h,norm_mul]
      exact (mul_le_mul (hE _) ((hK _ (hp h)).trans (le_max_left _ _))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simp [D,h]
  have hBG (p : ℝ≥0×Ω) (h : p.1 ≤ θ p.2) (hz : 0 ≤ V p.1 p.2) :
      B p ≤ E p.1*intervention f (V p.1 p.2) := by
    have H := clipped_intervention_gain_bound f hf.continuousOn (V p.1 p.2) (A p.1 p.2) hz
    dsimp only at H
    simpa only [B,if_pos h,E] using (max_le (mul_nonneg (Real.exp_pos _).le H.1)
      (mul_le_mul_of_nonneg_left H.2 (Real.exp_pos _).le))
  have hBInt : Integrable B μ := by
    refine Integrable.of_bound hBm (max M 0) ?_
    filter_upwards [hfB] with p hp
    by_cases h : p.1 ≤ θ p.2
    · rw [Real.norm_eq_abs,abs_of_nonneg (hB0 p)]
      calc
        _ ≤ E p.1*intervention f (V p.1 p.2) := hBG p h (hp h).1
        _ ≤ ‖E p.1‖ * ‖intervention f (V p.1 p.2)‖ := by
          exact (le_abs_self _).trans_eq (by rw [abs_mul,Real.norm_eq_abs,Real.norm_eq_abs])
        _ ≤ _ := (mul_le_mul (hE _) ((hM _ (hp h)).trans (le_max_left _ _))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simp [B,h]
  change Integrable D μ ∧ Integrable B μ ∧ (∀ᵐ p ∂μ, 0 ≤ B p) ∧ _
  refine ⟨hDInt,hBInt,ae_of_all _ hB0,?_⟩
  have hNeg : ∀ᵐ p ∂μ, D p+r*B p ≤ 0 := by
    filter_upwards [hfB] with p hp
    by_cases h : p.1 ≤ θ p.2
    · calc
        _ ≤ E p.1*G (V p.1 p.2) + r*(E p.1*intervention f (V p.1 p.2)) := by
          simpa only [D,if_pos h] using add_le_add_right
            (mul_le_mul_of_nonneg_left (hBG p h (hp h).1) hr) (E p.1*G (V p.1 p.2))
        _ = E p.1*(G (V p.1 p.2)+r*intervention f (V p.1 p.2)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hHJB _ (hp h))
    · simp [D,B,h]
  have H := integral_nonpos_of_ae hNeg
  change (∫ p, D p+r*B p ∂μ) ≤ 0 at H
  rw [integral_add hDInt (hBInt.const_mul _),integral_const_mul] at H
  exact H
