-- Prove2me | solution 1 for EntanglementCost.successive_readings
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-13T17:34:34.228104+00:00
-- url     : https://prove2.me/submissions/737a0755-dc6b-4507-8ba4-85ecbf23cd95

import Definitions.hex_5f.hex_97.Def_ECProfiles
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- EntanglementCost.Paths -/
section
/-! The posterior construction of Theorem 9 for continuous cost profiles. -/

namespace EntanglementCost
open Set

theorem readout_of_between {t u v : ℝ} (hu : 0 ≤ u) (hl : u < t)
    (hr : t < v) (hv : v ≤ 1) : Readout t u v := by
  let q := (t-u)/(v-u)
  have hq : 0 < q := div_pos (sub_pos.mpr hl) (sub_pos.mpr (hl.trans hr))
  have hq' : q < 1 :=
    (div_lt_one (sub_pos.mpr (hl.trans hr))).mpr (by linarith only [hr])
  have ht := hu.trans_lt hl
  have ht' := sub_pos.mpr (hr.trans_le hv)
  have he : (1-q)*u + q*v = t := by
    have h := div_mul_cancel₀ (t-u) (sub_pos.mpr (hl.trans hr)).ne'
    change q*(v-u) = t-u at h
    linarith only [h]
  have hz : 0 ≤ 1-q := sub_nonneg.mpr hq'.le
  refine ⟨q, q*(1-v)/(1-t), q*v/t, ⟨hq,hq'⟩, ⟨div_nonneg
    (mul_nonneg hq.le (sub_nonneg.mpr hv)) ht'.le, ?_⟩, ⟨div_nonneg
    (mul_nonneg hq.le (ht.trans hr).le) ht.le, ?_⟩,
    mul_div_cancel₀ _ ht'.ne', mul_div_cancel₀ _ ht.ne', ?_, ?_⟩
  · apply (div_le_one ht').mpr
    linarith only [he, mul_nonneg hz (sub_nonneg.mpr (hl.trans (hr.trans_le hv)).le)]
  · apply (div_le_one ht).mpr
    linarith only [he, mul_nonneg hz hu]
  · rw [mul_sub, mul_div_cancel₀ _ ht'.ne']
    linarith only [he]
  · rw [mul_sub, mul_div_cancel₀ _ ht.ne']
    linarith only [he]

private theorem build_schedule (f : ℝ → ℝ) (h : ContinuousOn f (Icc 0 1))
    (hf : f 0 = f 1) (gs : List ℝ) (hp : ∀ g ∈ gs, 0 < g)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (he : f a = f b) (hs : f a + gs.sum = f 0) (hne : gs ≠ []) :
    Schedule f a b gs := by
  induction gs generalizing a b with
  | nil => contradiction
  | cons g gs ih =>
    rw [List.sum_cons] at hs
    have hpos := hp g (List.mem_cons_self ..)
    have ht : ∀ x ∈ gs, 0 < x := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have next (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1)
        (h₁ : f u = f a + g) (h₂ : f v = f a + g)
        (hl : u ≤ a) (hr : b ≤ v) (tail : Schedule f u v gs) :
        Schedule f a b (g :: gs) := by
      have hl' : u < a := hl.lt_of_ne (fun heq => by rw [heq] at h₁; linarith)
      have hr' : b < v := hr.lt_of_ne (fun heq => by rw [← heq] at h₂; linarith)
      refine ⟨u,v,hu,hl',hr',hv,?_,tail⟩
      rintro t (rfl | rfl)
      · exact ⟨readout_of_between hu hl' (hab.trans_lt hr') hv, by linarith, by linarith⟩
      · exact ⟨readout_of_between hu (hl'.trans_le hab) hr' hv, by linarith, by linarith⟩
    by_cases hnil : gs = []
    · subst gs
      rw [List.sum_nil] at hs
      exact next 0 1 le_rfl le_rfl (by linarith) (by linarith) ha hb ⟨rfl,rfl⟩
    have hn : 0 ≤ gs.sum := List.sum_nonneg fun x hx => (ht x hx).le
    obtain ⟨u, hu, h₁⟩ := intermediate_value_Icc' ha
      (h.mono (Icc_subset_Icc le_rfl (hab.trans hb)))
      (show f a + g ∈ Icc (f a) (f 0) from ⟨by linarith, by linarith⟩)
    obtain ⟨v, hv, h₂⟩ := intermediate_value_Icc hb
      (h.mono (Icc_subset_Icc (ha.trans hab) le_rfl))
      (show f a + g ∈ Icc (f b) (f 1) from ⟨by linarith, by linarith⟩)
    exact next u v hu.1 hv.2 h₁ h₂ hu.2 hv.1
      (ih ht u v hu.1 (hu.2.trans (hab.trans hv.1)) hv.2 (h₁.trans h₂.symm) (by linarith) hnil)

/-- Any positive subdivision of the gap is achievable. Both outcomes
have strictly positive probability and give the requested gain. -/
theorem successive (f : ℝ → ℝ) (h : ContinuousOn f (Icc 0 1)) (hf : f 0 = f 1)
    (Δ : ℝ) (hΔ : 0 < Δ) (hmid : f (1/2) = f 0 - Δ/2)
    (gs : List ℝ) (hp : ∀ g ∈ gs, 0 < g) (hs : gs.sum = Δ/2) :
    Schedule f (1/2) (1/2) gs := by
  apply build_schedule f h hf gs hp _ _ (by norm_num) le_rfl (by norm_num) rfl (by linarith)
  rintro rfl
  rw [List.sum_nil] at hs
  linarith

end EntanglementCost
end

/- EntanglementCost.Readings -/
section
/-! Noisy and successive readings of actual bipartite states, Theorems 8 and 9. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy ProductState Real Set
open scoped Matrix

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

private theorem swapped (ρ : DensityMatrix (A × B)) (σ : DensityMatrix (C × D)) :
    cost (joint ρ σ) = cost (joint σ ρ) := by
  rw [← add_zero (cost (joint σ ρ))]
  apply cost_shift
  intro w
  rw [pack_joint,pack_joint,add_comm (pack ρ),add_zero]

private theorem realize (ρ σ : PairState) :
    ∃ ω : BitState, cost ω.left = cost ρ.state ∧ cost ω.right = cost σ.state ∧
      profile ω.left ω.right (1/2) = (cost ρ.state + cost σ.state - saving ρ σ)/2 := by
  obtain ⟨r,hr,he⟩ := blank ρ.state
  obtain ⟨s,hs,hf⟩ := blank σ.state
  let ω : BitState := ⟨_,_,joint ρ.state s,joint r σ.state⟩
  have hp : pack (joint ω.left ω.right) =
      pack (joint (joint (joint ρ.state σ.state) r) s) := by
    change pack (joint (joint ρ.state s) (joint r σ.state)) = _
    simp only [pack_joint]
    ac_rfl
  have hc : cost (joint ω.left ω.right) = cost (joint (joint (joint ρ.state σ.state) r) s) + 0 :=
    cost_shift fun w => by rw [hp,add_zero]
  refine ⟨ω,?_,?_,?_⟩
  · change cost (joint ρ.state s) = _
    rw [padded_cost _ hs,hf,zero_div,add_zero]
  · change cost (joint r σ.state) = _
    rw [swapped,padded_cost _ hr,he,zero_div,add_zero]
  · rw [profile,flaggedAt_half,fair_identity,hc,padded_cost _ hs,padded_cost _ hr,he,hf,saving]
    ring

private theorem pad (ω : BitState) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ v : BitState, ∀ t ∈ Icc (0:ℝ) 1,
      profile v.left v.right t = profile ω.left ω.right t + (1-t)*x+t*y := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max x y)
  obtain ⟨ψ,hψ,h₁⟩ := pure_qubits n x hx ((le_max_left _ _).trans hn.le)
  obtain ⟨χ,hχ,h₂⟩ := pure_qubits n y hy ((le_max_right _ _).trans hn.le)
  refine ⟨⟨_,_,joint ω.left ψ,joint ω.right χ⟩,?_⟩
  intro t ht
  change profile (joint ω.left ψ) (joint ω.right χ) t = _
  rw [profile_padded _ _ hψ hχ ht,h₁,h₂,add_assoc]

/-- Theorem 9. The initial state is fixed before the gain sequence is supplied. -/
private theorem construct_schedule (ρ σ : PairState) (h : 0 < saving ρ σ) :
    ∃ ω : BitState, cost ω.left = cost ω.right ∧
      ∀ gs : List ℝ, (∀ g ∈ gs, 0 < g) → gs.sum = saving ρ σ/2 →
        Schedule (fun s => cost (ω.posterior s)) (1/2) (1/2) gs := by
  obtain ⟨a,ha,hb,hm⟩ := realize ρ σ
  let M := max (cost ρ.state) (cost σ.state)
  obtain ⟨ω,hw⟩ := pad a (sub_nonneg.mpr (show cost ρ.state ≤ M from le_max_left _ _))
    (sub_nonneg.mpr (show cost σ.state ≤ M from le_max_right _ _))
  have h₀ := hw 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := hw 1 (right_mem_Icc.mpr zero_le_one)
  have h₂ := hw (1/2) (by constructor <;> norm_num)
  rw [profile_left,profile_left,ha] at h₀
  rw [profile_right,profile_right,hb] at h₁
  rw [hm] at h₂
  have he : cost ω.left = cost ω.right := by linarith only [h₀,h₁]
  refine ⟨ω,he,?_⟩
  intro gs hp hs
  exact successive (profile ω.left ω.right) (continuous_profile _ _)
    (by rw [profile_left,profile_right,he]) _ h
    (by rw [profile_left]; linarith only [h₀,h₂]) gs hp hs

end EntanglementCost
end
end

/- EntanglementCost.Instrument -/
section
/-! Classical response probabilities on the two sectors of Alice's bit. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Set Real
open scoped Matrix ComplexOrder

/-- The step in Theorem 9 preserves the pre-measurement density matrix
when the reported outcome is discarded. -/
theorem ignore_step (ω : BitState) {t u v : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (h : Readout t u v) :
    ∃ q ∈ Ioo (0:ℝ) 1,
      ((1-q : ℝ) : ℂ) • (ω.posterior u).matrix +
        (q : ℂ) • (ω.posterior v).matrix = (ω.posterior t).matrix := by
  obtain ⟨q,r₀,r₁,hq,_,_,_,h₁,_,h₂⟩ := h
  refine ⟨q,hq,?_⟩
  have he : (1-q)*u+q*v = t := by linarith only [h₁,h₂]
  have he' : (1-q)*(1-u)+q*(1-v) = 1-t := by linarith only [he]
  ext i j
  simp only [BitState.posterior,flaggedAt_eq ω.left ω.right hu,flaggedAt_eq ω.left ω.right hv,
    flaggedAt_eq ω.left ω.right ht, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,bias_entry]
  rw [mul_add, mul_add (q:ℂ), add_add_add_comm, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← add_mul, ← add_mul]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, he, he']

end EntanglementCost
end
end

open EntanglementCost Nonadditivity Entropy Set Real

theorem solution (ρ σ : PairState) (h : 0 < saving ρ σ) :
    ∃ ω : BitState, cost ω.left = cost ω.right ∧
      (∀ gs : List ℝ, (∀ g ∈ gs, 0 < g) → gs.sum = saving ρ σ/2 →
        Schedule (fun s => cost (ω.posterior s)) (1/2) (1/2) gs) ∧
      ∀ {t u v : ℝ}, t ∈ Icc (0:ℝ) 1 → u ∈ Icc (0:ℝ) 1 → v ∈ Icc (0:ℝ) 1 →
        Readout t u v → ∃ q ∈ Ioo (0:ℝ) 1,
          ((1-q : ℝ) : ℂ) • (ω.posterior u).matrix +
            (q : ℂ) • (ω.posterior v).matrix = (ω.posterior t).matrix := by
  obtain ⟨ω,he,hs⟩ := construct_schedule ρ σ h
  refine ⟨ω,he,hs,?_⟩
  intro t u v ht hu hv hr
  exact ignore_step ω ht hu hv hr
