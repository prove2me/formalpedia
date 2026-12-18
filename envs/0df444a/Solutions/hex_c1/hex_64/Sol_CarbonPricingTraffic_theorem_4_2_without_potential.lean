-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_4_2_without_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:44:38.094477+00:00
-- url     : https://prove2.me/submissions/7bb30156-6552-4340-91a3-2539f2a074bb

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_c9.hex_53.Thm_CarbonPricingTraffic_theorem_4_2_price_vector_bound
import Theorems.hex_ae.hex_18.Thm_CarbonPricingTraffic_theorem_4_2_price_step
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence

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
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (hτ : ContinuousOn τ N.feasible)
    (g : J → N.Flow → N.Flow) (hg : ∀ j, ContinuousOn (g j) N.feasible)
    (α β : J → ℝ) (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j))
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : N.StrictlyRespects g B y) (ρ : ℝ)
    (hρ : ∑ j, Inst.totalExt g j y / B j < ρ) :
    (∀ j, 0 ≤ (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)) ∧
    (N.WE τ g (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j))).Nonempty ∧
    (∀ x ∈ N.WE τ g (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)),
      N.Respects g (fun j => ρ * (α j / (1 - β j)) * B j) x) ∧
    N.StrictlyImplementable τ g (fun j => ρ * (α j / (1 - β j)) * B j) := by
  set D := sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) with hDdef
  set U := ∑ k, Inst.totalExt g k y / B k with hUdef
  set lam : J → ℝ := fun j => (D + 1) / ((ρ - U) * α j * B j) with hlamdef
  have hc : Continuous fun x : N.Flow => ∑ ip, τ y ip * (y ip - x ip) :=
    continuous_finset_sum _ fun ip _ => continuous_const.mul (continuous_const.sub (continuous_apply ip))
  have hbdd := (feasible_compact N).bddAbove_image hc.continuousOn
  have hDge : ∀ x ∈ N.feasible, ∑ ip, τ y ip * (y ip - x ip) ≤ D := fun x hx =>
    le_csSup hbdd ⟨x, hx, rfl⟩
  have hD0 : 0 ≤ D := by
    have := hDge y hy
    simp only [sub_self, mul_zero, Finset.sum_const_zero] at this
    exact this
  have hG0 : ∀ j, 0 ≤ Inst.totalExt g j y := fun j =>
    Finset.sum_nonneg fun ip _ => mul_nonneg ((hsmooth j).2.2.2.1 y hy ip) (hy.1 ip)
  have hBpos : ∀ j, 0 < B j := fun j => lt_of_le_of_lt (hG0 j) (hyB j)
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun j _ => div_nonneg (hG0 j) (hBpos j).le
  have hbound : ∀ x ∈ N.WE τ g lam, N.Respects g (fun j => ρ * (α j / (1 - β j)) * B j) x ∧
      ∀ j, 0 ≤ lam j := by
    intro x hx
    have hxF := hx.1
    have hlam0 : ∀ j, 0 ≤ lam j := fun j =>
      div_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) (hsmooth j).1.le) (hB j))
    have hb := (theorem_4_2_price_vector_bound N τ Φ hΦ g α β hsmooth y hy).1 lam hlam0 x hx
    have hGx : ∀ j, 0 ≤ Inst.totalExt g j x := fun j =>
      Finset.sum_nonneg fun ip _ => mul_nonneg ((hsmooth j).2.2.2.1 x hxF ip) (hxF.1 ip)
    have hVI : ∑ j, lam j * Inst.totalExt g j x ≤ ∑ ip, τ y ip * (y ip - x ip) +
        ∑ j, lam j * (α j * Inst.totalExt g j y + β j * Inst.totalExt g j x) := by
      have e1 : ∑ j, lam j * (1 - β j) * Inst.totalExt g j x =
          ∑ j, lam j * Inst.totalExt g j x - ∑ j, lam j * (β j * Inst.totalExt g j x) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have e2 : ∑ j, lam j * (α j * Inst.totalExt g j y + β j * Inst.totalExt g j x) =
          ∑ j, lam j * α j * Inst.totalExt g j y + ∑ j, lam j * (β j * Inst.totalExt g j x) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e1] at hb; rw [e2]; linarith
    have hps := theorem_4_2_price_step (fun j => Inst.totalExt g j x) (fun j => Inst.totalExt g j y)
      (fun j => α j * Inst.totalExt g j y + β j * Inst.totalExt g j x) α β B
      (∑ ip, τ y ip * (y ip - x ip)) D ρ (fun j => (hsmooth j).1) (fun j => (hsmooth j).2.2.1)
      hBpos hGx hD0 hρ hVI (hDge x hxF) (fun j => le_refl _)
    refine ⟨fun j => ?_, hlam0⟩
    have := hps.2.2.1 j
    rw [mul_div_assoc] at this
    exact this
  have hcont : ContinuousOn (Inst.pricedCost τ g lam) N.feasible := by
    refine continuousOn_pi.2 fun ip => ?_
    exact ((continuous_apply ip).comp_continuousOn hτ).add
      (continuousOn_finset_sum _ fun j _ =>
        continuousOn_const.mul ((continuous_apply ip).comp_continuousOn (hg j)))
  obtain ⟨x0, -, -, hW⟩ := lemma_3_1_wardrop_existence N _ hcont
  have hx0 : x0 ∈ N.WE τ g lam := hW
  have hlam0 := (hbound x0 hx0).2
  have hresp : ∀ x ∈ N.WE τ g lam, N.Respects g (fun j => ρ * (α j / (1 - β j)) * B j) x :=
    fun x hx => (hbound x hx).1
  refine ⟨hlam0, ⟨x0, hx0⟩, hresp, fun j => ?_, lam, hlam0, ⟨x0, hx0, hresp x0 hx0⟩, hresp⟩
  have hb := (hsmooth j).2.2.1
  exact mul_nonneg (mul_nonneg (by linarith) (div_nonneg (hsmooth j).1.le (by linarith))) (hB j)
