-- Prove2me | solution 1 for HealthRefPricing.PriceCompare.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:16:14.152733+00:00
-- url     : https://prove2.me/submissions/7485bfcb-b3ac-42ec-8f30-b685ff1e8b08

import Mathlib
import Definitions.hex_9e.hex_3d.Def_HealthRefPricing_PriceCompare_Model

open HealthRefPricing.PriceCompare

namespace A_Health

lemma der (m c γ b R x : ℝ) (hR : 0 < R) :
    HasDerivAt (fun x => m * (x - c) * (Real.exp (b - γ * x) / (R + Real.exp (b - γ * x))))
      (m * (Real.exp (b - γ * x) / (R + Real.exp (b - γ * x))) *
        (1 - (x - c) * γ * (R / (R + Real.exp (b - γ * x))))) x := by
  have he : HasDerivAt (fun x => Real.exp (b - γ * x)) (Real.exp (b - γ * x) * (-γ)) x := by
    have h1 : HasDerivAt (fun x => b - γ * x) (-γ) x := by
      simpa using ((hasDerivAt_id x).const_mul γ).const_sub b
    exact h1.exp
  have hpos : 0 < R + Real.exp (b - γ * x) := by have := Real.exp_pos (b - γ * x); linarith
  have hd := he.div (he.const_add R) hpos.ne'
  have hl : HasDerivAt (fun x => m * (x - c)) m x := by
    simpa using ((hasDerivAt_id x).sub_const c).const_mul m
  refine (hl.mul hd).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

end A_Health

theorem solution (P : Params) (hS : P.Standing) (hA2 : Assumption2 P)
    (p : Fin 2 → ℝ) (hp : IsEqRP P p) (h0 : ¬ IsValueBased P p 0) :
    ¬ IsValueBased P p 1 := by
  obtain ⟨hm, hγ, hc, ha, hct⟩ := hS
  unfold IsValueBased at h0 ⊢
  rw [not_le] at h0
  intro h1
  have dev : ∀ j x, profitRP P (Function.update p j x) j ≤ profitRP P p j :=
    fun j x => hp.2 j x (Set.mem_univ _)
  set U := Real.exp P.u0
  have hU : 0 < U := Real.exp_pos _
  -- explicit profit formulas
  have prof1 : ∀ x, profitRP P (Function.update p 1 x) 1 = P.m * (x - P.c) *
      (Real.exp (P.a 1 - P.γ * (P.ct + max 0 (x - P.ps))) /
        (U + (Real.exp (P.a 0 - P.γ * (P.ct + max 0 (p 0 - P.ps))) +
          Real.exp (P.a 1 - P.γ * (P.ct + max 0 (x - P.ps)))))) := by
    intro x
    simp [profitRP, share, oopRP, Fin.sum_univ_two, Function.update_apply, U, mul_assoc]
  have prof0 : ∀ x, profitRP P (Function.update p 0 x) 0 = P.m * (x - P.c) *
      (Real.exp (P.a 0 - P.γ * (P.ct + max 0 (x - P.ps))) /
        (U + (Real.exp (P.a 0 - P.γ * (P.ct + max 0 (x - P.ps))) +
          Real.exp (P.a 1 - P.γ * (P.ct + max 0 (p 1 - P.ps)))))) := by
    intro x
    simp [profitRP, share, oopRP, Fin.sum_univ_two, Function.update_apply, U, mul_assoc]
  have upd : ∀ j, Function.update p j (p j) = p := fun j => Function.update_eq_self j p
  -- step 1: p 1 = ps
  have hmax1 : max 0 (p 1 - P.ps) = 0 := max_eq_left (by linarith)
  have hp1 : p 1 = P.ps := by
    by_contra hne
    have hlt : p 1 < P.ps := lt_of_le_of_ne h1 hne
    have := dev 1 P.ps
    have hpe : profitRP P p 1 = profitRP P (Function.update p 1 (p 1)) 1 := by rw [upd]
    rw [hpe, prof1, prof1, hmax1, sub_self, max_self] at this
    have hS1 : 0 < Real.exp (P.a 1 - P.γ * (P.ct + 0)) /
        (U + (Real.exp (P.a 0 - P.γ * (P.ct + max 0 (p 0 - P.ps))) +
          Real.exp (P.a 1 - P.γ * (P.ct + 0)))) := by positivity
    have : P.m * (P.ps - P.c) * _ ≤ P.m * (p 1 - P.c) * _ := this
    nlinarith [mul_pos hm hS1]
  set e0 := Real.exp (P.a 0 - P.γ * (P.ct + (p 0 - P.ps))) with he0
  set e1 := Real.exp (P.a 1 - P.γ * P.ct) with he1
  have he0p : 0 < e0 := Real.exp_pos _
  have he1p : 0 < e1 := Real.exp_pos _
  have hmax0 : max 0 (p 0 - P.ps) = p 0 - P.ps := max_eq_right (by linarith)
  -- provider 0: interior first-order condition
  set b0 := P.a 0 - P.γ * P.ct + P.γ * P.ps
  have F0eq : ∀ x, P.ps < x → profitRP P (Function.update p 0 x) 0 =
      P.m * (x - P.c) * (Real.exp (b0 - P.γ * x) / ((U + e1) + Real.exp (b0 - P.γ * x))) := by
    intro x hx
    rw [prof0, max_eq_right (by linarith : (0:ℝ) ≤ x - P.ps), hmax1]
    have : P.a 0 - P.γ * (P.ct + (x - P.ps)) = b0 - P.γ * x := by simp only [b0]; ring
    rw [this, he1, add_zero]
    congr 2; ring
  have hloc0 : IsLocalMax (fun x => P.m * (x - P.c) *
      (Real.exp (b0 - P.γ * x) / ((U + e1) + Real.exp (b0 - P.γ * x)))) (p 0) := by
    filter_upwards [Ioi_mem_nhds h0] with x hx
    rw [← F0eq x hx, ← F0eq (p 0) h0, upd]
    exact dev 0 x
  have d0 := A_Health.der P.m P.c P.γ b0 (U + e1) (p 0) (by positivity)
  have foc0 := hloc0.hasDerivAt_eq_zero d0
  have hb0 : b0 - P.γ * p 0 = P.a 0 - P.γ * (P.ct + (p 0 - P.ps)) := by simp only [b0]; ring
  rw [hb0, ← he0] at foc0
  -- provider 1: one-sided condition at the kink
  set b1 := P.a 1 - P.γ * P.ct + P.γ * P.ps
  have F1eq : ∀ x, P.ps ≤ x → profitRP P (Function.update p 1 x) 1 =
      P.m * (x - P.c) * (Real.exp (b1 - P.γ * x) / ((U + e0) + Real.exp (b1 - P.γ * x))) := by
    intro x hx
    rw [prof1, max_eq_right (by linarith : (0:ℝ) ≤ x - P.ps), hmax0]
    have : P.a 1 - P.γ * (P.ct + (x - P.ps)) = b1 - P.γ * x := by simp only [b1]; ring
    rw [this, ← he0]
    congr 2; ring
  have hloc1 : IsLocalMaxOn (fun x => P.m * (x - P.c) *
      (Real.exp (b1 - P.γ * x) / ((U + e0) + Real.exp (b1 - P.γ * x)))) (Set.Ici P.ps) P.ps := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => ?_)
    have hx' : P.ps ≤ x := hx
    beta_reduce
    rw [← F1eq x hx', ← F1eq P.ps le_rfl, ← hp1, upd]
    exact dev 1 x
  have d1 := A_Health.der P.m P.c P.γ b1 (U + e0) P.ps (by positivity)
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Set.Ici P.ps) P.ps := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [segment_eq_Icc (by linarith)]
    exact Set.Icc_subset_Ici_self
  have foc1 := hloc1.hasFDerivWithinAt_nonpos d1.hasFDerivAt.hasFDerivWithinAt hcone
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at foc1
  have hb1 : b1 - P.γ * P.ps = P.a 1 - P.γ * P.ct := by simp only [b1]; ring
  rw [hb1, ← he1] at foc1
  -- comparison
  have hlt : e0 < e1 := by
    rw [he0, he1]; apply Real.exp_lt_exp.2
    nlinarith [mul_pos hγ (sub_pos.2 h0)]
  set T := U + e0 + e1
  have hT : 0 < T := by positivity
  have hS0 : 0 < e0 / (U + e1 + e0) := by positivity
  have hS1 : 0 < e1 / (U + e0 + e1) := by positivity
  have k0 : (p 0 - P.c) * P.γ * ((U + e1) / (U + e1 + e0)) = 1 := by
    have := mul_eq_zero.1 foc0
    rcases this with h | h
    · exfalso; rcases mul_eq_zero.1 h with h' | h'
      · linarith
      · linarith
    · linarith
  have k1 : 1 ≤ (P.ps - P.c) * P.γ * ((U + e0) / (U + e0 + e1)) := by
    have hpos : 0 < P.m * (e1 / (U + e0 + e1)) := mul_pos hm hS1
    by_contra hcon
    rw [not_le] at hcon
    have := mul_pos hpos (sub_pos.2 hcon)
    linarith
  have eT0 : U + e1 + e0 = T := by simp only [T]; ring
  have eT1 : U + e0 + e1 = T := rfl
  rw [eT0] at k0
  rw [eT1] at k1
  have k0' : (p 0 - P.c) * P.γ * (U + e1) = T := by
    field_simp at k0; linarith
  have k1' : T ≤ (P.ps - P.c) * P.γ * (U + e0) := by
    rw [mul_div_assoc'] at k1
    rwa [le_div_iff₀ hT, one_mul] at k1
  have hpc : 0 < P.ps - P.c := by
    by_contra hneg; rw [not_lt] at hneg
    have : (P.ps - P.c) * P.γ * (U + e0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hγ.le) (by positivity)
    linarith
  have : (P.ps - P.c) * P.γ * (U + e0) < (P.ps - P.c) * P.γ * (U + e1) :=
    mul_lt_mul_of_pos_left (by linarith) (mul_pos hpc hγ)
  have : (P.ps - P.c) * P.γ * (U + e1) < (p 0 - P.c) * P.γ * (U + e1) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hγ) (by positivity)
  linarith
