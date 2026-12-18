-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_prices_closed_interval
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:42:49.95873+00:00
-- url     : https://prove2.me/submissions/0fcb10c9-e074-4c32-aea5-e2f2ae99dcca

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_42.hex_52.Thm_CarbonPricingTraffic_section_4_1_constant_externalities
import Theorems.hex_1e.hex_7a.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_iff_optimal
import Theorems.hex_0c.hex_f1.Thm_CarbonPricingTraffic_section_5_3_prices_dual_maximizers
import Theorems.hex_f4.hex_f3.Thm_CarbonPricingTraffic_section_5_3_prices_convex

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

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (B : ℝ) (hB : 0 ≤ B) (hfeas : ∃ x ∈ N.feasible, N.G1 g0 x ≤ B) :
    {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t}.Nonempty ∧
      IsClosed {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t} ∧
      Convex ℝ {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t} := by
  have hdual := section_5_3_prices_dual_maximizers N τ Φ hΦ g0 hg0 B hB hfeas
  simp only at hdual
  set v : ℝ → ℝ := fun s => sInf ((fun y => Φ y + s * N.G1 g0 y) '' N.feasible) with hv
  have hFne : N.feasible.Nonempty := CarbonPricingTraffic.Aux.feasible_nonempty N
  have hGc : Continuous fun y : N.Flow => N.G1 g0 y := by
    simp only [Inst.G1]; fun_prop
  have hΦc : ContinuousOn Φ N.feasible :=
    hΦ.1.1.continuousOn.mono fun y hy => (fun ip => hy.1 ip : (0 : N.Flow) ≤ y)
  have hbdd : ∀ s : ℝ, BddBelow ((fun y => Φ y + s * N.G1 g0 y) '' N.feasible) := fun s =>
    (CarbonPricingTraffic.Aux.feasible_compact N).bddBelow_image
      (hΦc.add (continuous_const.mul hGc).continuousOn)
  -- `c ≤ v t` iff `c ≤ Φ y + t G y` for all feasible `y`
  have hiff : ∀ t c, c ≤ v t ↔ ∀ y ∈ N.feasible, c ≤ Φ y + t * N.G1 g0 y := by
    intro t c
    constructor
    · intro h y hy; exact h.trans (csInf_le (hbdd t) ⟨y, hy, rfl⟩)
    · intro h
      exact le_csInf (hFne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)
  -- the price set as an intersection of closed half-lines
  have hset : {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t} =
      Set.Ici 0 ∩ ⋂ (s : ℝ) (_ : 0 ≤ s) (y : N.Flow) (_ : y ∈ N.feasible),
        {t : ℝ | v s - s * B + t * B ≤ Φ y + t * N.G1 g0 y} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter]
    constructor
    · rintro ⟨ht, hp⟩
      refine ⟨ht, fun s hs y hy => ?_⟩
      have h1 := (hdual t ht).1 hp s hs
      have h2 : v s - s * B + t * B ≤ v t := by simp only [hv]; linarith
      exact (hiff t _).1 h2 y hy
    · rintro ⟨ht, hall⟩
      refine ⟨ht, (hdual t ht).2 fun s hs => ?_⟩
      have := (hiff t (v s - s * B + t * B)).2 (fun y hy => hall s hs y hy)
      simp only [hv] at this ⊢
      linarith
  refine ⟨?_, ?_, section_5_3_prices_convex N τ Φ hΦ g0 hg0 B hB hfeas⟩
  · -- a market equilibrium exists: an optimal solution of the capped program
    have hBF : N.BudgetFeasible (Inst.constExt (fun (_ : Unit) => g0)) (fun _ => B) := by
      obtain ⟨x, hx, hxB⟩ := hfeas
      exact ⟨fun _ => hB, x, hx, fun _ => by
        simpa [Inst.totalExt, Inst.constExt, Inst.G1] using hxB⟩
    obtain ⟨⟨xs, ⟨hxsF, hxsB⟩, hxso⟩, -⟩ := section_4_1_constant_externalities N τ Φ hΦ
      (fun _ => g0) (fun _ => hg0) (fun _ => B) hBF
    obtain ⟨t₀, hME⟩ := (section_5_3_market_equilibrium_iff_optimal N τ Φ hΦ g0 hg0 B hB xs).2
      ⟨hxsF, by simpa [Inst.totalExt, Inst.constExt, Inst.G1] using hxsB (),
        fun y hy hyB => hxso y ⟨hy, fun _ => by
          simpa [Inst.totalExt, Inst.constExt, Inst.G1] using hyB⟩⟩
    exact ⟨t₀, hME.1, xs, hME⟩
  · rw [hset]
    refine isClosed_Ici.inter (isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_iInter fun y => isClosed_iInter fun _ => ?_)
    exact isClosed_le (by fun_prop) (by fun_prop)
