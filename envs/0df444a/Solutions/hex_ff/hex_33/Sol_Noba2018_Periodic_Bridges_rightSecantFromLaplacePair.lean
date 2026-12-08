-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.rightSecantFromLaplacePair
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:31:20.264132+00:00
-- url     : https://prove2.me/submissions/6b0b6fa4-f64b-4e05-90cf-b9520afe76da

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (F : ℝ → ℝ) (M c : ℝ) (hM : 1 ≤ M)
    (hc : Real.exp (1-M) < c) (hFn : ∀ t ≥ 0, 0 ≤ F t)
    (hFm : MonotoneOn F (Ici 0))
    (hLap : ∀ᶠ θ : ℝ in atTop,
      IntegrableOn (fun t => Real.exp (-θ*t)*F t) (Ioi 0) ∧
      IntegrableOn (fun t => Real.exp (-(M*θ)*t)*F t) (Ioi 0) ∧
      c*(∫ t in Ioi (0 : ℝ), Real.exp (-θ*t)*F t) ≤
         ∫ t in Ioi (0 : ℝ), Real.exp (-(M*θ)*t)*F t)
    (hLarge : Tendsto (fun θ : ℝ => θ^2*(∫ t in Ioi (0 : ℝ), Real.exp (-θ*t)*F t)) atTop atTop) :
    Tendsto (fun x : ℝ => F x/x) (𝓝[>] (0 : ℝ)) atTop := by
  let e := Real.exp (1-M)
  have hce : 0 < c-e := sub_pos.2 hc
  have h1 (θ : ℝ) (hθ : 0 < θ)
      (H : IntegrableOn (fun t => Real.exp (-θ*t)*F t) (Ioi 0) ∧
        IntegrableOn (fun t => Real.exp (-(M*θ)*t)*F t) (Ioi 0) ∧
        c*(∫ t in Ioi (0 : ℝ), Real.exp (-θ*t)*F t) ≤
           ∫ t in Ioi (0 : ℝ), Real.exp (-(M*θ)*t)*F t) :
      (c-e)*(θ^2*(∫ t in Ioi (0 : ℝ), Real.exp (-θ*t)*F t)) ≤ F θ⁻¹/θ⁻¹ := by
    let x := θ⁻¹
    have hx : 0 < x := inv_pos.2 hθ
    let G := fun t : ℝ => Real.exp (-(M*θ)*t)*F t
    let J := fun t : ℝ => Real.exp (-θ*t)*F t
    have hsplit : Ioc (0 : ℝ) x ∪ Ioi x = Ioi 0 := by
      ext y
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · rintro (⟨hy,_⟩|hy)
        · exact hy
        · exact hx.trans hy
      · intro hy
        exact (le_or_gt y x).elim (fun h => Or.inl ⟨hy,h⟩) Or.inr
    have hd : Disjoint (Ioc (0 : ℝ) x) (Ioi x) := Set.disjoint_left.2
      (fun _ ha hb => hb.not_ge ha.2)
    have hiA := H.2.1.mono_set (show Ioc (0 : ℝ) x ⊆ Ioi 0 from Ioc_subset_Ioi_self)
    have hiB := H.2.1.mono_set (Ioi_subset_Ioi hx.le)
    have hiJ := H.1.mono_set (Ioi_subset_Ioi hx.le)
    have hA : (∫ t in Ioc (0 : ℝ) x, G t) ≤ x*F x := by
      have hC : IntegrableOn (fun _ : ℝ => F x) (Ioc 0 x) volume := integrableOn_const (by simp)
      have Q := setIntegral_mono_on hiA hC measurableSet_Ioc (fun t ht => by
        have hE : Real.exp (-(M*θ)*t) ≤ 1 := Real.exp_le_one_iff.2
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by linarith) hθ.le)) ht.1.le)
        exact (mul_le_of_le_one_left (hFn t ht.1.le) hE).trans (hFm ht.1.le hx.le ht.2))
      simpa [G,Real.volume_Ioc,hx.le,measureReal_def,smul_eq_mul] using Q
    have hB : (∫ t in Ioi x, G t) ≤ e*(∫ t in Ioi (0 : ℝ), J t) := by
      have hP : (∫ t in Ioi x, G t) ≤ ∫ t in Ioi x, e*J t := by
        apply setIntegral_mono_on hiB (hiJ.const_mul _) measurableSet_Ioi
        intro t ht
        have hxt : 1 ≤ θ*t := by
          have Q : θ*x ≤ θ*t := mul_le_mul_of_nonneg_left ht.le hθ.le
          rwa [show θ*x = 1 from mul_inv_cancel₀ hθ.ne'] at Q
        have he : -((M-1)*θ*t) ≤ 1-M := by nlinarith [mul_nonneg (show 0 ≤ M-1 by linarith) (sub_nonneg.mpr hxt)]
        have hExp : Real.exp (-(M*θ)*t) ≤ e*Real.exp (-θ*t) := by
          rw [show -(M*θ)*t = -((M-1)*θ*t)+(-θ*t) by ring,Real.exp_add]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (Real.exp_nonneg _)
        exact (mul_le_mul_of_nonneg_right hExp (hFn t (hx.trans ht).le)).trans_eq (by simp [J,mul_assoc])
      rw [integral_const_mul] at hP
      have hJ0 : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ J t := by
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
        exact mul_nonneg (Real.exp_nonneg _) (hFn t ht.le)
      exact hP.trans (mul_le_mul_of_nonneg_left
        (setIntegral_mono_set H.1 hJ0 (Ioi_subset_Ioi hx.le).eventuallyLE) (Real.exp_nonneg _))
    have hSplit : (∫ t in Ioi (0 : ℝ), G t) =
        (∫ t in Ioc (0 : ℝ) x, G t)+(∫ t in Ioi x, G t) := by
      rw [← hsplit]; exact setIntegral_union hd measurableSet_Ioi hiA hiB
    have hL : (c-e)*(∫ t in Ioi (0 : ℝ), J t) ≤ x*F x := by
      have hp := H.2.2
      change c*(∫ t in Ioi (0 : ℝ), J t) ≤ ∫ t in Ioi (0 : ℝ), G t at hp
      rw [hSplit] at hp
      linarith [add_le_add hA hB]
    have HH := mul_le_mul_of_nonneg_left hL (sq_nonneg θ)
    have hmul : θ*x = 1 := mul_inv_cancel₀ hθ.ne'
    have hxx : θ^2*x = θ := by
      calc
        θ^2*x = θ*(θ*x) := by ring
        _ = θ := by rw [hmul,mul_one]
    have hdv : F x/x = θ*F x := by dsimp [x]; rw [div_inv_eq_mul,mul_comm]
    change (c-e)*(θ^2*(∫ t in Ioi (0 : ℝ), J t)) ≤ F x/x
    rw [hdv]
    calc
      _ = θ^2*((c-e)*(∫ t in Ioi (0 : ℝ), J t)) := by ring
      _ ≤ θ^2*(x*F x) := HH
      _ = θ*F x := by rw [← mul_assoc,hxx]
  have H := (tendsto_const_mul_atTop_of_pos hce).2 hLarge
  refine tendsto_atTop.2 fun A => ?_
  have T : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  filter_upwards [T.eventually hLap, self_mem_nhdsWithin (a:=(0 : ℝ)) (s:=Ioi 0),
    T.eventually (tendsto_atTop.1 H A)] with x hxL hx hAx
  have hx0 : 0 < x := hx
  have HH := h1 x⁻¹ (inv_pos.mpr hx0) hxL
  rw [inv_inv] at HH
  exact hAx.trans HH
