-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_marginal_cost_tolls
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:07:13.667908+00:00
-- url     : https://prove2.me/submissions/31cb1d9b-19ac-463f-9286-44bc8336a97e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (xs : N.Flow) (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let θ : E → ℝ := fun e => load xs e * t' e (load xs e)
    (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip ≤ ∑ ip, τ y ip * y ip) →
      N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) xs ∧
      ((∀ e z, 0 ≤ z → 0 ≤ t' e z) → ∀ e, 0 ≤ θ e) := by
  classical
  intro load τ θ hopt
  have hload0 : ∀ e, 0 ≤ load xs e := fun e => Finset.sum_nonneg fun ip _ => hxs.1 ip
  refine ⟨⟨hxs, fun i p q hp => ?_⟩, fun hmono e => mul_nonneg (hload0 e) (hmono e _ (hload0 e))⟩
  -- total travel time in edge form
  have hswap : ∀ y : N.Flow, ∑ ip, τ y ip * y ip = ∑ e, load y e * t e (load y e) := by
    intro y
    simp only [τ, load, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ip _ => ?_
    split_ifs <;> ring
  set m : E → ℝ := fun e => t e (load xs e) + θ e with hm
  have hMC : ∀ r : N.P i, τ xs ⟨i, r⟩ + ∑ e ∈ Finset.univ.filter (uses ⟨i, r⟩), θ e =
      ∑ e, (if uses ⟨i, r⟩ e then (1:ℝ) else 0) * m e := by
    intro r
    simp only [τ, ← Finset.sum_add_distrib, Finset.sum_filter, hm]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  show τ xs ⟨i, p⟩ + ∑ e ∈ Finset.univ.filter (uses ⟨i, p⟩), θ e ≤
    τ xs ⟨i, q⟩ + ∑ e ∈ Finset.univ.filter (uses ⟨i, q⟩), θ e
  rw [hMC, hMC]
  by_contra hlt
  push Not at hlt
  by_cases hpq : p = q
  · subst hpq; exact lt_irrefl _ hlt
  have hne : (⟨i, q⟩ : N.Path) ≠ ⟨i, p⟩ := fun h => hpq (sigma_mk_injective h).symm
  set D : E → ℝ := fun e => (if uses ⟨i, q⟩ e then (1:ℝ) else 0) - (if uses ⟨i, p⟩ e then 1 else 0)
    with hD
  let δ : N.Flow := Pi.single (⟨i, q⟩ : N.Path) 1 - Pi.single (⟨i, p⟩ : N.Path) 1
  -- the perturbed flows
  have hfeas : ∀ s, 0 ≤ s → s ≤ xs ⟨i, p⟩ → xs + s • δ ∈ N.feasible := by
    intro s hs0 hs1
    refine ⟨fun k => ?_, fun i' => ?_⟩
    · simp only [δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hk1 : k = ⟨i, q⟩
      · subst hk1; simp [Pi.single_apply, hne]; linarith [hxs.1 ⟨i, q⟩]
      · by_cases hk2 : k = ⟨i, p⟩
        · subst hk2; simp [hne.symm]; linarith
        · simp [Pi.single_apply, hk1, hk2]; exact hxs.1 k
    · simp only [δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hxs.2 i']
      have h : ∀ r : N.P i, ∑ p' : N.P i', s * ((Pi.single (⟨i, r⟩ : N.Path) (1 : ℝ) : N.Flow) ⟨i', p'⟩) =
          if i' = i then s else 0 := by
        intro r
        by_cases hi : i' = i
        · subst hi; simp [Pi.single_apply, sigma_mk_injective.eq_iff]
        · simp [Pi.single_apply, hi]
      rw [h q, h p]; ring
  have hsingle : ∀ (a : N.Path) (e : E),
      ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), (Pi.single a (1:ℝ) : N.Flow) ip =
        if uses a e then 1 else 0 := by
    intro a e
    rw [Finset.sum_filter, Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  have hloadpert : ∀ s e, load (xs + s • δ) e = load xs e + s * D e := by
    intro s e
    simp only [load, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsingle, hsingle, hD]
    ring
  let ψ : ℝ → ℝ := fun s => ∑ e, (load xs e + s * D e) * t e (load xs e + s * D e)
  have hψ : ∀ s, ∑ ip, τ (xs + s • δ) ip * (xs + s • δ) ip = ψ s := by
    intro s
    rw [hswap]
    exact Finset.sum_congr rfl fun e _ => by rw [hloadpert]
  have hder : HasDerivAt ψ (∑ e, D e * m e) 0 := by
    have : ∀ e ∈ (Finset.univ : Finset E), HasDerivAt
        (fun s => (load xs e + s * D e) * t e (load xs e + s * D e)) (D e * m e) 0 := by
      intro e _
      have h1 : HasDerivAt (fun s => load xs e + s * D e) (D e) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (D e)).const_add (load xs e)
      have h2 := (ht e (load xs e + 0 * D e)).comp (0:ℝ) h1
      have h3 := h1.mul h2
      refine h3.congr_deriv ?_
      simp only [hm, θ, zero_mul, add_zero, Function.comp]
      ring
    exact HasDerivAt.fun_sum this
  have hneg : ∑ e, D e * m e < 0 := by
    have e1 : ∑ e, D e * m e = ∑ e, (if uses ⟨i, q⟩ e then (1:ℝ) else 0) * m e -
        ∑ e, (if uses ⟨i, p⟩ e then (1:ℝ) else 0) * m e := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by simp only [hD]; ring
    rw [e1]; linarith
  have hslope := hder.tendsto_slope_zero_right
  have hev : ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), s⁻¹ • (ψ (0 + s) - ψ 0) < 0 :=
    hslope.eventually (eventually_lt_nhds hneg)
  have hev2 : ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), s ∈ Set.Ioo 0 (xs ⟨i, p⟩) :=
    Ioo_mem_nhdsGT hp
  obtain ⟨s, hs1, hs2⟩ := (hev.and hev2).exists
  have hmin := hopt _ (hfeas s hs2.1.le hs2.2.le)
  rw [hψ] at hmin
  have h0 : ∑ ip, τ xs ip * xs ip = ψ 0 := by
    have := hψ 0
    simp only [zero_smul, add_zero] at this
    exact this
  rw [h0] at hmin
  rw [zero_add, smul_eq_mul] at hs1
  have : ψ s - ψ 0 < 0 := by
    have hspos : 0 < s := hs2.1
    by_contra hc
    push Not at hc
    have := mul_nonneg (inv_nonneg.2 hspos.le) hc
    linarith
  linarith
