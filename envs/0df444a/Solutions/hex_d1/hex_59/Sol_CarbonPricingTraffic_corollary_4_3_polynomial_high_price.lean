-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3_polynomial_high_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:33:59.363913+00:00
-- url     : https://prove2.me/submissions/0ef615dd-9f65-4e4d-9526-a4143dc4835c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_4b.hex_54.Thm_CarbonPricingTraffic_theorem_4_2_price_bound
import Theorems.hex_03.hex_1d.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_smooth

namespace CarbonPricingTraffic.Aux

open Inst

lemma feasible_closed (N : Inst) : IsClosed N.feasible := by
  have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
  have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
  exact h1.inter h2

lemma feasible_le (N : Inst) {x : N.Flow} (hx : x ∈ N.feasible) (ip : N.Path) :
    x ip ≤ N.d ip.1 := by
  obtain ⟨i, p⟩ := ip
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1 ⟨i, q⟩)
    (Finset.mem_univ p)

lemma feasible_compact (N : Inst) : IsCompact N.feasible := by
  refine (isCompact_Icc (a := (0 : N.Flow)) (b := fun ip => N.d ip.1)).of_isClosed_subset
    (feasible_closed N) fun x hx => ⟨fun ip => hx.1 ip, fun ip => feasible_le N hx ip⟩

lemma feasible_nonempty (N : Inst) : N.feasible.Nonempty := by
  classical
  let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
  refine ⟨fun ip => if ip.2 = p0 ip.1 then N.d ip.1 else 0, fun ip => ?_, fun i => ?_⟩
  · dsimp only; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp

lemma feasible_convex (N : Inst) : Convex ℝ N.feasible := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 ip)) (mul_nonneg hb (hy.1 ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2 i, hy.2 i]
    rw [← add_mul, hab, one_mul]

/-- linear functionals are continuous -/
lemma continuous_lin {N : Inst} (c : N.Flow) : Continuous fun x : N.Flow => ∑ ip, c ip * x ip :=
  continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)

/-- a pairing of converging sequences converges -/
lemma tendsto_pair {κ : Type} [Fintype κ] {c x : ℕ → κ → ℝ} {c₀ x₀ : κ → ℝ}
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => ∑ ip, c n ip * x n ip) Filter.atTop (nhds (∑ ip, c₀ ip * x₀ ip)) :=
  tendsto_finsetSum _ fun ip _ =>
    ((continuous_apply ip).tendsto _ |>.comp hc).mul ((continuous_apply ip).tendsto _ |>.comp hx)

/-- composition with a function continuous on `F` -/
lemma tendsto_on {N : Inst} {f : N.Flow → N.Flow} (hf : ContinuousOn f N.feasible)
    {x : ℕ → N.Flow} {x₀ : N.Flow} (hxF : ∀ n, x n ∈ N.feasible) (hx₀ : x₀ ∈ N.feasible)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀)) :=
  (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hxF⟩)

end CarbonPricingTraffic.Aux

open CarbonPricingTraffic CarbonPricingTraffic.Aux in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ x ∈ N.WE τ (fun (_ : Unit) => fun x k =>
          ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => t),
        ∀ y ∈ N.feasible,
          Inst.totalExt (fun (_ : Unit) => fun x k =>
            ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () x ≤
          Inst.totalExt (fun (_ : Unit) => fun x k =>
            ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () y / (1 - betaFn d) + ε := by
  intro ε hε
  set g : N.Flow → N.Flow := fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ) with hgdef
  have hsm := corollary_4_3_polynomial_smooth N δ hδ K d hd hK a ha
  have hβ : 0 < 1 - betaFn d := by linarith [hsm.2.2.1]
  have hgc : Continuous g := by
    refine continuous_pi fun k => ?_
    refine continuous_finset_sum _ fun κ hκ => continuous_finset_sum _ fun e _ => ?_
    refine continuous_const.mul (continuous_const.mul ?_)
    exact (Real.continuous_rpow_const (hK κ hκ).1).comp
      (continuous_finset_sum _ fun l _ => continuous_const.mul (continuous_apply l))
  have hGc : ContinuousOn (Inst.totalExt (fun (_ : Unit) => g) ()) N.feasible := by
    refine Continuous.continuousOn ?_
    unfold Inst.totalExt
    exact continuous_finset_sum _ fun ip _ =>
      ((continuous_apply ip).comp hgc).mul (continuous_apply ip)
  obtain ⟨ys, hys, hmin⟩ := (feasible_compact N).exists_isMinOn (feasible_nonempty N) hGc
  obtain ⟨-, h2⟩ := theorem_4_2_price_bound N τ Φ hΦ g _ _ hsm ys hys
  obtain ⟨t₀, ht₀, h⟩ := h2 ε hε
  refine ⟨t₀, ht₀, fun t ht x hx y hy => ?_⟩
  have hb := h t ht x hx
  have hm := hmin hy
  simp only [Set.mem_setOf_eq] at hm
  have : 1 / (1 - betaFn d) * Inst.totalExt (fun (_ : Unit) => g) () ys ≤
      1 / (1 - betaFn d) * Inst.totalExt (fun (_ : Unit) => g) () y :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  rw [div_eq_mul_one_div (Inst.totalExt (fun (_ : Unit) => g) () y), mul_comm _ (1 / (1 - betaFn d))]
  linarith
