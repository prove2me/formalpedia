-- Prove2me | solution 1 for CarbonPricingTraffic.example_4_3_externality_at_most_doubles
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:28:33.517004+00:00
-- url     : https://prove2.me/submissions/b5e8f172-68e2-4694-a03b-85bfcb10af4c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_73.hex_e9.Thm_CarbonPricingTraffic_example_4_3_potential
import Theorems.hex_84.hex_e2.Thm_CarbonPricingTraffic_lemma_4_1_approximate_monotone

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 2, d_pos := fun _ => two_pos }
    -- paths: 0 = upper (s,v,t), 1 = lower (s,w,t), 2 = zig-zag (s,v,w,t)
    let xsv : N.Flow → ℝ := fun x => x ⟨(), 0⟩ + x ⟨(), 2⟩
    let xwt : N.Flow → ℝ := fun x => x ⟨(), 1⟩ + x ⟨(), 2⟩
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 3) = 2 then 1 / 4 else 0
    let g : Unit → N.Flow → N.Flow := fun _ x ip =>
      if (ip.2 : Fin 3) = 0 then xsv x + 5 / 2 else
        if (ip.2 : Fin 3) = 1 then 5 / 2 + xwt x else xsv x + xwt x
    let Ψ : N.Flow → ℝ := fun x =>
      xsv x ^ 2 / 2 + xwt x ^ 2 / 2 + 5 / 2 * (x ⟨(), 0⟩ + x ⟨(), 1⟩)
    (∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → Ψ x ≤ Inst.totalExt g () x ∧ Inst.totalExt g () x ≤ 2 * Ψ x) ∧
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ →
        ∀ x₁ ∈ N.WE τ g (fun _ => t₁), ∀ x₂ ∈ N.WE τ g (fun _ => t₂),
          Inst.totalExt g () x₂ ≤ 2 * Inst.totalExt g () x₁ := by
  intro N xsv xwt τ g Ψ
  have hpot : IsConvexPotential N.feasible Ψ (g ()) := example_4_3_potential.1
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ + f ⟨(), 2⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_three (fun p => f ⟨default, p⟩)
  obtain ⟨f01, f02, f10, f12, f20, f21⟩ : ((0 : Fin 3) ≠ 1) ∧ ((0 : Fin 3) ≠ 2) ∧ ((1 : Fin 3) ≠ 0) ∧
      ((1 : Fin 3) ≠ 2) ∧ ((2 : Fin 3) ≠ 0) ∧ ((2 : Fin 3) ≠ 1) := by decide
  have hG : ∀ x : N.Flow, Inst.totalExt g () x =
      xsv x ^ 2 + xwt x ^ 2 + 5 / 2 * (x ⟨(), 0⟩ + x ⟨(), 1⟩) := by
    intro x
    simp only [Inst.totalExt]
    rw [hsum]
    simp [g, xsv, xwt, f10, f20, f21]
    ring
  have hsand : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) →
      Ψ x ≤ Inst.totalExt g () x ∧ Inst.totalExt g () x ≤ 2 * Ψ x := by
    intro x hx
    rw [hG]
    have h0 := hx ⟨(), 0⟩
    have h1 := hx ⟨(), 1⟩
    simp only [Ψ]
    constructor <;> nlinarith [sq_nonneg (xsv x), sq_nonneg (xwt x)]
  refine ⟨hsand, fun t₁ t₂ ht₁ ht x₁ hx₁ x₂ hx₂ => ?_⟩
  -- a linear convex potential of the constant travel times
  set p2 : N.Flow →L[ℝ] ℝ := ContinuousLinearMap.proj (⟨(), 2⟩ : N.Path) with hp2
  set Φ : N.Flow → ℝ := fun x => (1 / 4 : ℝ) * p2 x with hΦdef
  have hΦd : ∀ x, HasFDerivAt Φ ((1 / 4 : ℝ) • p2) x := fun x =>
    (p2.hasFDerivAt (x := x)).const_mul (1 / 4 : ℝ)
  have hall : ∀ ip : N.Path, ip = ⟨(), 0⟩ ∨ ip = ⟨(), 1⟩ ∨ ip = ⟨(), 2⟩ := by
    rintro ⟨u, p⟩
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  have hΦ : IsConvexPotential N.feasible Φ τ := by
    refine ⟨⟨fun x _ => (hΦd x).differentiableAt.differentiableWithinAt, fun x hx a => ?_⟩, ?_⟩
    · have hx0 : x ∈ Set.Ici (0 : N.Flow) := fun ip => hx.1 ip
      have hU : UniqueDiffOn ℝ (Set.Ici (0 : N.Flow)) := by
        refine uniqueDiffOn_convex (convex_Ici (0 : N.Flow)) ⟨fun _ => 1, ?_⟩
        rw [mem_interior]
        refine ⟨Set.pi Set.univ (fun _ => Set.Ioi 0), fun y hy => ?_,
          isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
        exact fun i => (hy i (Set.mem_univ i)).le
      rw [(hΦd x).hasFDerivWithinAt.fderivWithin (hU x hx0)]
      rcases hall a with rfl | rfl | rfl <;> simp [p2, τ, f02, f12]
    · refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
      simp only [Φ, p2, ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hgeq : (fun (_ : Unit) => g ()) = g := by funext u; rfl
  have key := lemma_4_1_approximate_monotone N τ Φ hΦ (g ()) Ψ hpot 1 zero_le_one
    (by rw [hgeq]; intro x hx; have := hsand x hx.1; norm_num at this ⊢; exact this)
    t₁ t₂ ht₁ ht x₁ x₂ (by rw [hgeq]; exact hx₁) (by rw [hgeq]; exact hx₂)
  rw [hgeq] at key
  norm_num at key
  exact key
