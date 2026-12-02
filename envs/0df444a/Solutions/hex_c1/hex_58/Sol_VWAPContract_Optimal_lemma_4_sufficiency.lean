-- Prove2me | solution 1 for VWAPContract.Optimal.lemma_4_sufficiency
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:05:54.872607+00:00
-- url     : https://prove2.me/submissions/44f576c3-e385-4f08-84ca-a31571013da3

import Mathlib
import Definitions.hex_00.hex_24.Def_VWAPContract_Optimal_Model

set_option autoImplicit false
open MeasureTheory

-- Conditional-mean and cost-comparison proofs are reused from public ACCEPTED
-- submission ac3ecc11-3137-4fb4-9f75-c4feaf9c93d2, with the terminal contract changed
-- according to the current theorem assumptions.
open VWAPContract.Optimal in
/-- Conditional mean zero (mean `mu`) of the shocks against any bounded `eta`-measurable weight. -/
lemma vwap_noise {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model T Ω) (hM : M.Standing)
    (G : (Fin T → ℝ) → ℝ) (hG : Measurable G) (C : ℝ) (hC : ∀ ω, |G (M.eta ω)| ≤ C)
    (t : Fin T) :
    Integrable (fun ω => G (M.eta ω)) M.P ∧
    Integrable (fun ω => G (M.eta ω) * M.eps ω t) M.P ∧
    ∫ ω, G (M.eta ω) * M.eps ω t ∂M.P = M.mu * ∫ ω, G (M.eta ω) ∂M.P := by
  obtain ⟨hP, -, hη, -, -, hεi, hce, -⟩ := hM
  have hle : etaAlg M ≤ ‹MeasurableSpace Ω› := hη.comap_le
  have hGm : StronglyMeasurable[etaAlg M] (fun ω => G (M.eta ω)) :=
    (hG.comp (comap_measurable M.eta)).stronglyMeasurable
  have hGa : AEStronglyMeasurable (fun ω => G (M.eta ω)) M.P :=
    (hG.comp hη).aestronglyMeasurable
  have hGi : Integrable (fun ω => G (M.eta ω)) M.P :=
    Integrable.of_bound hGa C (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)
  have hprod : Integrable (fun ω => G (M.eta ω) * M.eps ω t) M.P :=
    (hεi t).bdd_mul hGa (c := C) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)
  refine ⟨hGi, hprod, ?_⟩
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := M.P) hGm hprod (hεi t)
  calc ∫ ω, G (M.eta ω) * M.eps ω t ∂M.P
      = ∫ ω, (M.P[(fun ω => G (M.eta ω)) * (fun ω => M.eps ω t) | etaAlg M]) ω ∂M.P := by
        rw [integral_condExp hle]; rfl
    _ = ∫ ω, G (M.eta ω) * M.mu ∂M.P := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, hce t] with ω h1 h2
        rw [h1, Pi.mul_apply, h2]
    _ = M.mu * ∫ ω, G (M.eta ω) ∂M.P := by
        rw [integral_mul_const, mul_comm]

open VWAPContract.Optimal in
lemma vwap_cost_split {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model T Ω)
    (X : (Fin T → ℝ) → (Fin T → ℝ)) (ω : Ω) :
    cost M X ω = ∑ t, M.h (X (M.eta ω) t / M.eta ω t) * X (M.eta ω) t
      + ∑ t, X (M.eta ω) t * M.eps ω t := by
  unfold cost price
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

open VWAPContract.Optimal in
/-- Finite Jensen: the first-best impact cost is a pointwise lower bound. -/
lemma vwap_fb_lower {T : ℕ} (hfun : ℝ → ℝ)
    (hconv : StrictConvexOn ℝ (Set.Ici 0) (fun y => y * hfun y))
    (e x : Fin T → ℝ) (he : ∀ t, 0 < e t) (hx : ∀ t, 0 ≤ x t) (hs : ∑ t, x t = 1)
    (hS : 0 < ∑ t, e t) :
    hfun (1 / ∑ t, e t) ≤ ∑ t, hfun (x t / e t) * x t := by
  set S := ∑ t, e t with hSdef
  have hw0 : ∀ t ∈ Finset.univ, 0 ≤ e t / S := fun t _ => div_nonneg (he t).le hS.le
  have hw1 : ∑ t, e t / S = 1 := by rw [← Finset.sum_div, div_self hS.ne']
  have hmem : ∀ t ∈ Finset.univ, x t / e t ∈ Set.Ici (0:ℝ) :=
    fun t _ => Set.mem_Ici.2 (div_nonneg (hx t) (he t).le)
  have J := hconv.convexOn.map_sum_le hw0 hw1 hmem
  have hpt : ∑ t, (e t / S) • (x t / e t) = 1 / S := by
    simp only [smul_eq_mul]
    rw [show (1:ℝ) / S = (∑ t, x t) / S by rw [hs], Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by field_simp [(he t).ne']
  have hval : ∑ t, (e t / S) • ((x t / e t) * hfun (x t / e t))
      = (∑ t, hfun (x t / e t) * x t) / S := by
    simp only [smul_eq_mul]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by field_simp [(he t).ne']
  rw [hpt, hval] at J
  have := (le_div_iff₀ hS).1 J
  have e3 : 1 / S * hfun (1 / S) * S = hfun (1 / S) := by field_simp
  linarith


open VWAPContract.Optimal

theorem solution {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model T Ω) (hM : M.Standing)
    (τ : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (hτ : IsContract τ) (hIC : IC M τ xFB)
    (hPay : pay M τ xFB =ᵐ[M.P] cost M xFB) :
    IsOptimal M τ := by
  have hM' := hM
  obtain ⟨hP, hT, hη, hε, hηpos, hεi, hce, hhm, hhmono, hconv, hvolm, hvolpos, hvolV, hVanti,
    humono, hucon, hhint⟩ := hM'
  haveI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hSpos : ∀ e : Fin T → ℝ, (∀ t, 0 < e t) → 0 < ∑ t, e t := fun e he =>
    Finset.sum_pos (fun t _ => he t) Finset.univ_nonempty
  -- the first-best policy
  have hpolFB : IsPolicy (xFB (T := T)) := by
    refine ⟨?_, fun e he => ⟨fun t => div_nonneg (he t).le (hSpos e he).le, ?_⟩⟩
    · unfold xFB; fun_prop
    · unfold xFB; rw [← Finset.sum_div, div_self (hSpos e he).ne']
  have hcontract : IsContract (tauVWAP (T := T)) := by
    unfold IsContract
    show Measurable (fun q : (Fin T → ℝ) × (Fin T → ℝ) => (∑ t, q.1 t * q.2 t) / ∑ s, q.2 s)
    fun_prop
  -- schedule facts for any policy along the path
  have hsched : ∀ X : (Fin T → ℝ) → (Fin T → ℝ), IsPolicy X → ∀ ω,
      (∀ t, 0 ≤ X (M.eta ω) t) ∧ ∑ t, X (M.eta ω) t = 1 := fun X hX ω =>
    hX.2 _ (hηpos ω)
  -- noise term of the cost of any policy has mean mu
  have hnoiseX : ∀ X : (Fin T → ℝ) → (Fin T → ℝ), IsPolicy X →
      Integrable (fun ω => ∑ t, X (M.eta ω) t * M.eps ω t) M.P ∧
      ∫ ω, ∑ t, X (M.eta ω) t * M.eps ω t ∂M.P = M.mu := by
    intro X hX
    have hXt : ∀ t, Measurable (fun e => X e t) := fun t =>
      (measurable_pi_apply t).comp hX.1
    have hb : ∀ t ω, |X (M.eta ω) t| ≤ 1 := by
      intro t ω
      obtain ⟨h0, h1⟩ := hsched X hX ω
      rw [abs_of_nonneg (h0 t), ← h1]
      exact Finset.single_le_sum (fun s _ => h0 s) (Finset.mem_univ t)
    have hN := fun t => vwap_noise M hM (fun e => X e t) (hXt t) 1 (hb t) t
    refine ⟨integrable_finsetSum _ fun t _ => (hN t).2.1, ?_⟩
    rw [integral_finsetSum _ fun t _ => (hN t).2.1]
    simp_rw [fun t => (hN t).2.2]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun t _ => (hN t).1]
    simp_rw [fun ω => (hsched X hX ω).2]
    simp
  -- first-best cost
  have hFBimp : ∀ ω, ∑ t, M.h (xFB (M.eta ω) t / M.eta ω t) * xFB (M.eta ω) t
      = M.h (1 / ∑ t, M.eta ω t) := by
    intro ω
    have hS := hSpos _ (hηpos ω)
    have : ∀ t, xFB (M.eta ω) t / M.eta ω t = 1 / ∑ t, M.eta ω t := by
      intro t; unfold xFB; field_simp [(hηpos ω t).ne']
    simp_rw [this]
    rw [← Finset.mul_sum, (hsched _ hpolFB ω).2, mul_one]
  have hcostFB : ∀ ω, cost M xFB ω
      = M.h (1 / ∑ t, M.eta ω t) + ∑ t, xFB (M.eta ω) t * M.eps ω t := by
    intro ω; rw [vwap_cost_split, hFBimp]
  have hcostFBi : Integrable (cost M xFB) M.P := by
    have := hhint.add (hnoiseX _ hpolFB).1
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply]; rw [hcostFB]
  -- pay equals cost under VWAP with the first-best schedule
  have hpayFB : ∀ ω, pay M tauVWAP xFB ω = cost M xFB ω := by
    intro ω
    have hS := hSpos _ (hηpos ω)
    have hx : ∀ t, 0 < xFB (M.eta ω) t := fun t => div_pos (hηpos ω t) hS
    have hv : ∀ t, M.vol (xFB (M.eta ω) t) (M.eta ω t)
        = xFB (M.eta ω) t * M.V (1 / ∑ t, M.eta ω t) := by
      intro t
      rw [hvolV _ _ (hx t) (hηpos ω t)]
      congr 2; unfold xFB; field_simp [(hηpos ω t).ne']
    obtain ⟨t0⟩ := (inferInstance : Nonempty (Fin T))
    have hVpos : 0 < M.V (1 / ∑ t, M.eta ω t) := by
      have := hvolpos _ _ (hx t0).le (hηpos ω t0)
      rw [hv t0] at this
      exact pos_of_mul_pos_right this (hx t0).le
    unfold pay tauVWAP mktVol cost
    simp_rw [hv]
    rw [← Finset.sum_mul, (hsched _ hpolFB ω).2, one_mul]
    rw [div_eq_iff hVpos.ne']
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hutilFB : ∀ ω, dealerUtil M tauVWAP xFB ω = M.u 0 := by
    intro ω; unfold dealerUtil; rw [hpayFB, sub_self]
  have hEUFB : dealerEU M tauVWAP xFB = M.u 0 := by
    unfold dealerEU; simp_rw [hutilFB]; simp
  -- integrated cost comparison: first best is cheapest in expectation
  have hcost_le : ∀ X : (Fin T → ℝ) → (Fin T → ℝ), IsPolicy X → Integrable (cost M X) M.P →
      ∫ ω, cost M xFB ω ∂M.P ≤ ∫ ω, cost M X ω ∂M.P := by
    intro X hX hXi
    obtain ⟨hNi, hNe⟩ := hnoiseX X hX
    obtain ⟨hNFi, hNFe⟩ := hnoiseX _ hpolFB
    have hIi : Integrable (fun ω => cost M X ω - ∑ t, X (M.eta ω) t * M.eps ω t) M.P :=
      hXi.sub hNi
    have h1 : ∫ ω, cost M X ω ∂M.P
        = ∫ ω, (cost M X ω - ∑ t, X (M.eta ω) t * M.eps ω t) ∂M.P + M.mu := by
      rw [integral_sub hXi hNi, hNe]; ring
    have h2 : ∫ ω, cost M xFB ω ∂M.P = ∫ ω, M.h (1 / ∑ t, M.eta ω t) ∂M.P + M.mu := by
      simp_rw [hcostFB]
      rw [integral_add hhint hNFi, hNFe]
    rw [h1, h2]
    have : ∫ ω, M.h (1 / ∑ t, M.eta ω t) ∂M.P
        ≤ ∫ ω, (cost M X ω - ∑ t, X (M.eta ω) t * M.eps ω t) ∂M.P := by
      refine integral_mono hhint hIi fun ω => ?_
      simp only
      rw [vwap_cost_split, add_sub_cancel_right]
      obtain ⟨h0, h1⟩ := hsched X hX ω
      exact vwap_fb_lower M.h hconv _ _ (hηpos ω) h0 h1 (hSpos _ (hηpos ω))
    linarith
  have hutilτ : dealerUtil M τ xFB =ᵐ[M.P] fun _ => M.u 0 := by
    filter_upwards [hPay] with ω hω
    simp only [dealerUtil, hω, sub_self]
  have hEUτ : dealerEU M τ xFB = M.u 0 := by
    unfold dealerEU
    rw [integral_congr_ae hutilτ]
    simp
  refine ⟨xFB, ⟨hτ, hpolFB, hcostFBi.congr hPay.symm, hcostFBi,
    (integrable_const (M.u 0)).congr hutilτ.symm, ?_, hIC⟩, ?_⟩
  · unfold IR
    rw [hEUτ]
  · intro τ' X' hF
    obtain ⟨-, hX', hpay', hcost', hutil', hIR', -⟩ := hF
    have hJ : ∫ ω, M.u ((fun ω => pay M τ' X' ω - cost M X' ω) ω) ∂M.P
        ≤ M.u (∫ ω, (pay M τ' X' ω - cost M X' ω) ∂M.P) :=
      hucon.le_map_integral (hucon.continuousOn isOpen_univ) isClosed_univ
        (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (hpay'.sub hcost') hutil'
    have hIR'' : M.u 0 ≤ M.u (∫ ω, (pay M τ' X' ω - cost M X' ω) ∂M.P) :=
      hIR'.trans hJ
    have h0 : 0 ≤ ∫ ω, (pay M τ' X' ω - cost M X' ω) ∂M.P := humono.le_iff_le.1 hIR''
    rw [integral_sub hpay' hcost'] at h0
    have := hcost_le X' hX' hcost'
    have hpe : ∫ ω, pay M τ xFB ω ∂M.P = ∫ ω, cost M xFB ω ∂M.P :=
      integral_congr_ae hPay
    linarith
