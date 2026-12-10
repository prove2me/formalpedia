-- Prove2me | solution 1 for Mata2024.Bridges.canonicalBandRewardKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:09:53.404975+00:00
-- url     : https://prove2.me/submissions/f5793a27-ba7b-4734-bdb4-6db316fc66d6

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_0f.hex_e8.Thm_Noba2021_Bridges_positiveWidthReflectionPath
import Theorems.hex_23.hex_ff.Thm_Noba2021_Bridges_cappedFiltrationCoordinate
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_b9.hex_b3.Thm_Noba2021_Bridges_measurableENNRealSubtypeExtension
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (b α C : ℝ) (hb : 0 < b) (hα : 0 < α) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hfm : Measurable f) (hf : ∀ x∈Icc 0 b, ‖f x‖≤C) :
    ∃ G : ℝ × (ℝ≥0→ℝ) → ℝ, Measurable G ∧ (∀ z, ‖G z‖≤C/α) ∧
      ∀ x : ℝ, ∀ p : ℝ≥0→ℝ, IsCadlag p →
        let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
        G (x,p)=∫ t in Ici (0:ℝ),Real.exp (-α*t)*f (Y t-Lst Y b t+Rst Y b t) := by
  let S : Set (ℝ × (ℝ≥0→ℝ)) := {z | IsCadlag z.2}
  let Y (z : S) (t : ℝ) := if t<0 then 0 else z.val.1+z.val.2 t.toNNReal
  let W (z : S) (t : ℝ≥0) := Y z t-Lst (Y z) b t+Rst (Y z) b t
  have hy (z : S) : PathHyp (Y z) b :=
    Noba2021.Bridges.initialAtomPathHyp z.val.2 z.property z.val.1 b hb
  have hm (t : ℝ) : Measurable (fun z : S => Y z t) := by
    by_cases h : t < 0
    · simpa only [Y,if_pos h] using (measurable_const (a:=(0:ℝ)))
    · have h₁ : Measurable (fun z : S => z.val.1) := measurable_fst.comp measurable_subtype_coe
      have h₂ : Measurable (fun z : S => z.val.2 t.toNNReal) :=
        (measurable_pi_apply t.toNNReal).comp (measurable_snd.comp measurable_subtype_coe)
      have HE : (fun z : S => Y z t) = (fun z : S => z.val.1+z.val.2 t.toNNReal) :=
        funext (fun z => if_neg h)
      rw [HE]
      exact h₁.add h₂
  have hWm (t : ℝ≥0) : Measurable (fun z : S => W z t) := by
    have H := Noba2021.Bridges.cappedFiltrationCoordinate Y b t t.coe_nonneg hy (fun s _ => hm s)
    exact ((hm t).sub H.1).add H.2
  have hWc (z : S) (t : ℝ≥0) : ContinuousWithinAt (W z) (Ici t) t := by
    obtain ⟨L,R,hL,hR,_,_⟩ := (Noba2021.Bridges.positiveWidthReflectionPath (Y z) b (hy z)).2
    have hL' := (L.right_continuous (t:ℝ)).comp NNReal.continuous_coe.continuousWithinAt
      (fun (_ : ℝ≥0) hs => show (t:ℝ) ≤ _ by exact_mod_cast hs)
    have hR' := (R.right_continuous (t:ℝ)).comp NNReal.continuous_coe.continuousWithinAt
      (fun (_ : ℝ≥0) hs => show (t:ℝ) ≤ _ by exact_mod_cast hs)
    have eY : (fun s : ℝ≥0 => Y z s) = fun s => z.val.1+z.val.2 s := by
      funext s
      simp only [Y,if_neg (not_lt.mpr s.coe_nonneg),Real.toNNReal_coe]
    have h1 : ContinuousWithinAt (fun s : ℝ≥0 => Y z s) (Ici t) t := by
      rw [eY]
      exact continuousWithinAt_const.add (z.property t).1
    have eW : W z = fun v : ℝ≥0 => Y z v-L v+R v := by
      funext v
      change Y z (v:ℝ)-Lst (Y z) b (v:ℝ)+Rst (Y z) b (v:ℝ)=_
      simp only [hL,hR]
    rw [eW]
    exact (h1.sub hL').add hR'
  obtain ⟨E,hmE,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  have hj : Measurable (fun p : S×ℝ => W p.1 p.2.toNNReal) := by
    have H := hmE.comp (((measurable_pi_lambda _ hWm).comp measurable_fst).prodMk measurable_snd.real_toNNReal)
    convert H using 1
    funext p
    exact (hE (W p.1) (hWc p.1) p.2.toNNReal).symm
  let A (z : S) := ∫ t in Ici (0:ℝ),Real.exp (-α*t)*f (W z t.toNNReal)
  have hA : Measurable A := (((measurable_snd.const_mul (-α)).exp).mul
    (hfm.comp hj)).stronglyMeasurable.integral_prod_right'.measurable
  have hE (z : S) : ‖A z‖ ≤ C/α := by
    let μ : Measure ℝ := volume.restrict (Ici 0)
    have hi : Integrable (fun t : ℝ => Real.exp (-α*t)) μ :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0)
    have hB (t : ℝ) : W z t.toNNReal ∈ Icc 0 b :=
      (Noba2021.Bridges.positiveWidthReflectionPath (Y z) b (hy z)).1 _
    have H := norm_integral_le_of_norm_le (f:= fun t : ℝ => Real.exp (-α*t)*f (W z t.toNNReal))
      (hi.mul_const C) (ae_of_all _ fun t => by
        rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hf _ (hB t)) (Real.exp_nonneg _))
    apply H.trans_eq
    rw [integral_mul_const]
    change (∫ t in Ici (0:ℝ),Real.exp (-α*t))*C = _
    rw [← restrict_Ioi_eq_restrict_Ici,integral_exp_mul_Ioi (neg_neg_of_pos hα)]
    simp [div_eq_mul_inv,mul_comm]
  obtain ⟨G₁,hm₁,h₁⟩ := Noba2021.Bridges.measurableENNRealSubtypeExtension S
    (fun z => ENNReal.ofReal (A z)) hA.ennreal_ofReal
  obtain ⟨G₂,hm₂,h₂⟩ := Noba2021.Bridges.measurableENNRealSubtypeExtension S
    (fun z => ENNReal.ofReal (-A z)) hA.neg.ennreal_ofReal
  let B := C/α
  let G (z : ℝ×(ℝ≥0→ℝ)) := max (-B) (min B ((G₁ z).toReal-(G₂ z).toReal))
  have hB : 0 ≤ B := div_nonneg hC hα.le
  refine ⟨G,measurable_const.max (measurable_const.min
    ((ENNReal.measurable_toReal.comp hm₁).sub (ENNReal.measurable_toReal.comp hm₂))),?_,?_⟩
  · intro z
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  · intro x p hp
    let z : S := ⟨(x,p),hp⟩
    suffices HG : G z.val=A z by
      rw [show G (x,p)=G z.val from rfl,HG]
      apply setIntegral_congr_fun measurableSet_Ici
      intro t ht
      dsimp only [W]
      simp only [Real.coe_toNNReal _ ht]
      rfl
    have h : (G₁ z.val).toReal-(G₂ z.val).toReal=A z := by
      rw [h₁ z,h₂ z]
      by_cases ha : 0 ≤ A z
      · rw [ENNReal.toReal_ofReal ha,ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr ha),ENNReal.toReal_zero,sub_zero]
      · have hb := le_of_not_ge ha
        rw [ENNReal.ofReal_eq_zero.mpr hb,ENNReal.toReal_zero,ENNReal.toReal_ofReal (neg_nonneg.mpr hb),zero_sub,neg_neg]
    have hc : -B ≤ A z ∧ A z ≤ B := abs_le.mp (by simpa only [Real.norm_eq_abs,B] using hE z)
    simp only [G,h,min_eq_right hc.2,max_eq_right hc.1]
