-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3_strict_implementability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:40:02.706664+00:00
-- url     : https://prove2.me/submissions/0ec0ad6f-220b-4d5b-87ed-9d6316976c48

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1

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

namespace CarbonPricingTraffic.C51

open Filter Topology Set

theorem uniqueDiffOn_orthant {ι : Type} [Fintype ι] : UniqueDiffOn ℝ (Ici (0 : ι → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : ι → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le


/-- `Φ + t Ψ` is a convex potential of `τ + t g` for `t ≥ 0`. -/
theorem pot_add (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (t : ℝ) (ht : 0 ≤ t) :
    IsConvexPotential N.feasible (fun x => Φ x + t * Ψ x)
      (Inst.pricedCost τ (fun (_ : Unit) => g) (fun _ => t)) := by
  obtain ⟨⟨hdΦ, hgΦ⟩, hcΦ⟩ := hΦ
  obtain ⟨⟨hdΨ, hgΨ⟩, hcΨ⟩ := hΨ
  refine ⟨⟨hdΦ.add (hdΨ.const_mul t), fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
    have h1 : HasFDerivWithinAt (fun x => Φ x + t * Ψ x)
        (fderivWithin ℝ Φ (Ici 0) x + t • fderivWithin ℝ Ψ (Ici 0) x) (Ici 0) x :=
      (hdΦ x hx0).hasFDerivWithinAt.add ((hdΨ x hx0).hasFDerivWithinAt.const_mul t)
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, hgΦ x hx a, hgΨ x hx a, smul_eq_mul]
    simp only [Inst.pricedCost, Fintype.univ_unit, Finset.sum_singleton]
  · exact hcΦ.add (hcΨ.smul ht)

end CarbonPricingTraffic.C51

open CarbonPricingTraffic CarbonPricingTraffic.C51 in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (d : ℝ) (hd : 0 ≤ d)
    (hsand : ∀ x ∈ N.feasible, Ψ x ≤ Inst.totalExt (fun (_ : Unit) => g) () x ∧
      Inst.totalExt (fun (_ : Unit) => g) () x ≤ (d + 1) * Ψ x)
    (B : ℝ) (hB : 0 ≤ B) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : Inst.totalExt (fun (_ : Unit) => g) () y < B) :
    (∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t →
      (N.WE τ (fun (_ : Unit) => g) (fun _ => t)).Nonempty ∧
        ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
          Inst.totalExt (fun (_ : Unit) => g) () x ≤ (d + 1) * B) ∧
      N.StrictlyImplementable τ (fun (_ : Unit) => g) (fun _ => (d + 1) * B) := by
  have hK := CarbonPricingTraffic.Aux.feasible_compact N
  have hsub : N.feasible ⊆ Set.Ici (0 : N.Flow) := fun z hz => (fun ip => hz.1 ip : (0 : N.Flow) ≤ z)
  have hΦc : ContinuousOn Φ N.feasible := hΦ.1.1.continuousOn.mono hsub
  obtain ⟨m, hm⟩ := hK.bddBelow_image hΦc
  have hm' : ∀ z ∈ N.feasible, m ≤ Φ z := fun z hz => hm ⟨z, hz, rfl⟩
  set δ := B - Inst.totalExt (fun (_ : Unit) => g) () y with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set C := Φ y - m with hC
  have hC0 : 0 ≤ C := by have := hm' y hy; rw [hC]; linarith
  set t₀ := C / δ + 1 with ht₀
  have ht₀0 : 0 < t₀ := by rw [ht₀]; have := div_nonneg hC0 hδ0.le; linarith
  have hd1 : 0 ≤ d + 1 := by linarith
  have key : ∀ t, t₀ ≤ t →
      (N.WE τ (fun (_ : Unit) => g) (fun _ => t)).Nonempty ∧
        ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
          Inst.totalExt (fun (_ : Unit) => g) () x ≤ (d + 1) * B := by
    intro t ht
    have htp : 0 < t := ht₀0.trans_le ht
    have ht0 : 0 ≤ t := htp.le
    have hP := proposition_4_1 N _ _ (pot_add N τ Φ hΦ g Ψ hΨ t ht0)
    refine ⟨hP.2.1, fun x hx => ?_⟩
    have hmin := (hP.1 x hx.1).1 hx y hy
    have hx1 := hm' x hx.1
    have hCt : C ≤ δ * t := by
      have := mul_le_mul_of_nonneg_left ht hδ0.le
      rw [ht₀, mul_add, mul_div_cancel₀ _ hδ0.ne'] at this
      linarith
    have hΨy := (hsand y hy).1
    have hΨx : t * Ψ x ≤ t * B := by
      have h1 : t * Ψ x ≤ t * Ψ y + C := by rw [hC]; linarith
      have h2 : t * Ψ y ≤ t * (B - δ) := by
        apply mul_le_mul_of_nonneg_left _ ht0; rw [hδ]; linarith
      nlinarith
    have hΨB : Ψ x ≤ B := le_of_mul_le_mul_left hΨx htp
    calc Inst.totalExt (fun (_ : Unit) => g) () x ≤ (d + 1) * Ψ x := (hsand x hx.1).2
      _ ≤ (d + 1) * B := mul_le_mul_of_nonneg_left hΨB hd1
  refine ⟨⟨t₀, ht₀0.le, key⟩, ⟨fun _ => mul_nonneg (by linarith) hB, fun _ => t₀,
    fun _ => ht₀0.le, ?_, ?_⟩⟩
  · obtain ⟨hne, hall⟩ := key t₀ le_rfl
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun _ => hall x hx⟩
  · intro x hx _
    exact (key t₀ le_rfl).2 x hx
