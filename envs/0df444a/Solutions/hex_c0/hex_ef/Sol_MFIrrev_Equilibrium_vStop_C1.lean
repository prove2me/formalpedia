-- Prove2me | solution 1 for MFIrrev.Equilibrium.vStop_C1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:03:30.964897+00:00
-- url     : https://prove2.me/submissions/e0e2124e-e3ae-4f34-8bf9-a1cd53bf9dd5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_45.hex_f7.Thm_MFIrrev_Equilibrium_vStop_concave
import Theorems.hex_5a.hex_31.Thm_MFIrrev_Equilibrium_vStop_continuation_ode
import Theorems.hex_9c.hex_ca.Thm_MFIrrev_Equilibrium_vStop_smooth_fit
import Theorems.hex_ed.hex_21.Thm_MFIrrev_Equilibrium_vStop_antitone
import Theorems.hex_a1.hex_d7.Thm_MFIrrev_Equilibrium_vStop_le_kappa
import Theorems.hex_c5.hex_1d.Thm_MFIrrev_Equilibrium_vStop_lt_kappa

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevC1
open MFIrrev.Equilibrium

/-- gluing: a function that is constant on `(0, a]`, `C²` on `(a, ∞)`, continuous, and whose
derivative tends to `0` at `a⁺` is `C¹` on `(0, ∞)` -/
theorem c1_glue {f : ℝ → ℝ} {a c : ℝ} (ha : 0 ≤ a)
    (hflat : ∀ y, 0 < y → y ≤ a → f y = c) (hcont : ContinuousOn f (Ioi 0))
    (hC2 : ContDiffOn ℝ 2 f (Ioi a))
    (hsf : 0 < a → Tendsto (deriv f) (𝓝[>] a) (𝓝 0)) :
    ContDiffOn ℝ 1 f (Ioi 0) := by
  rcases ha.eq_or_lt with h0 | hpos
  · rw [h0]; exact hC2.of_le (by norm_num)
  have hsf := hsf hpos
  -- derivative on the flat part
  have hD0 : ∀ y ∈ Ioo 0 a, HasDerivAt f 0 y := by
    intro y hy
    have : f =ᶠ[𝓝 y] fun _ => c := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu using hflat u hu.1 hu.2.le
    exact (hasDerivAt_const y c).congr_of_eventuallyEq this
  have hdiff2 : DifferentiableOn ℝ f (Ioi a) := hC2.differentiableOn two_ne_zero
  have hD2 : ContinuousOn (deriv f) (Ioi a) :=
    hC2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  -- derivative at the junction
  have hDa : HasDerivAt f 0 a := by
    have hA : HasDerivWithinAt f 0 (Ici a) a :=
      hasDerivWithinAt_Ici_of_tendsto_deriv hdiff2
        ((hcont.continuousAt (Ioi_mem_nhds hpos)).continuousWithinAt) self_mem_nhdsWithin hsf
    have hB : HasDerivWithinAt f 0 (Iic a) a := by
      apply hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 0 a)
        (fun y hy => (hD0 y hy).differentiableAt.differentiableWithinAt)
        ((hcont.continuousAt (Ioi_mem_nhds hpos)).continuousWithinAt)
        (Ioo_mem_nhdsLT hpos)
      apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
      filter_upwards [Ioo_mem_nhdsLT hpos] with y hy using (hD0 y hy).deriv.symm
    have := hB.union hA
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨?_, by simp, ?_⟩
  · intro y hy
    have hy0 : 0 < y := hy
    rcases lt_trichotomy y a with hlt | heq | hgt
    · exact (hD0 y ⟨hy0, hlt⟩).differentiableAt.differentiableWithinAt
    · rw [heq]; exact hDa.differentiableAt.differentiableWithinAt
    · exact (hdiff2 y hgt).differentiableAt (Ioi_mem_nhds hgt) |>.differentiableWithinAt
  · rw [contDiffOn_zero]
    intro y hy
    have hy0 : 0 < y := hy
    apply ContinuousAt.continuousWithinAt
    rcases lt_trichotomy y a with hlt | heq | hgt
    · have : deriv f =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds (show y ∈ Ioo 0 a from ⟨hy0, hlt⟩)] with u hu
        exact (hD0 u hu).deriv
      exact (continuousAt_const).congr this.symm
    · rw [heq, continuousAt_iff_continuous_left_right]
      constructor
      · show Tendsto (deriv f) (𝓝[≤] a) (𝓝 (deriv f a))
        rw [hDa.deriv]
        apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
        filter_upwards [Ioc_mem_nhdsLE hpos] with u hu
        rcases hu.2.lt_or_eq with hl | he
        · exact (hD0 u ⟨hu.1, hl⟩).deriv.symm
        · rw [he]; exact hDa.deriv.symm
      · rw [← continuousWithinAt_Ioi_iff_Ici]
        show Tendsto (deriv f) (𝓝[>] a) (𝓝 (deriv f a))
        rw [hDa.deriv]; exact hsf
    · exact hD2.continuousAt (Ioi_mem_nhds hgt)

end MFIrrevC1

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) :
    ∀ j, ContDiffOn ℝ 1 (fun y => vStop m P S Q y j) (Ioi 0) := by
  have hanti := vStop_antitone m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  have hlt := vStop_lt_kappa m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  have hle := vStop_le_kappa m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  have hconc := vStop_concave m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  have hcont : ∀ j, ContinuousOn (fun y => vStop m P S Q y j) (Ioi 0) := fun j => by
    have := (hconc j).continuousOn_interior
    rwa [interior_Ici] at this
  -- the thresholds: infima of the continuation sets
  set C : Fin 2 → Set ℝ := fun j => {y | 0 < y ∧ vStop m P S Q y j < m.κ} with hCdef
  have hne : ∀ j, (C j).Nonempty := by
    intro j
    set y0 := max 1 ((eta m Q j - (m.ρ + m.δ) * m.κ) / (2 * m.c) + 1) with hy0
    have hy0p : 0 < y0 := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h1 : (eta m Q j - (m.ρ + m.δ) * m.κ) / (2 * m.c) + 1 ≤ y0 := le_max_right _ _
    have h2 : eta m Q j - 2 * m.c * y0 - (m.ρ + m.δ) * m.κ < 0 := by
      have : eta m Q j - (m.ρ + m.δ) * m.κ < 2 * m.c * y0 := by
        rw [← div_lt_iff₀' (by positivity)]; linarith
      linarith
    exact ⟨y0, hy0p, hlt j y0 hy0p h2⟩
  have hbdd : ∀ j, BddBelow (C j) := fun j => ⟨0, fun y hy => hy.1.le⟩
  set a : Fin 2 → ℝ := fun j => sInf (C j) with hadef
  have ha0 : ∀ j, 0 ≤ a j := fun j => le_csInf (hne j) fun y hy => hy.1.le
  have hreg : ∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y) := by
    intro j y hy
    constructor
    · intro hv
      have hca : ContinuousAt (fun z => vStop m P S Q z j) y :=
        (hcont j).continuousAt (Ioi_mem_nhds hy)
      have hev : ∀ᶠ z in 𝓝 y, vStop m P S Q z j < m.κ ∧ 0 < z :=
        (hca.eventually_lt continuousAt_const hv).and (Ioi_mem_nhds hy)
      obtain ⟨z, hzy, hz⟩ := hev.exists_lt
      exact lt_of_le_of_lt (csInf_le (hbdd j) ⟨hz.2, hz.1⟩) hzy
    · intro hay
      obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt (hne j) hay
      exact lt_of_le_of_lt (hanti j hz.1 hy hzy.le) hz.2
  have hflat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → vStop m P S Q y j = m.κ := by
    intro j y hy hya
    have h1 : ¬ vStop m P S Q y j < m.κ := fun h => absurd ((hreg j y hy).1 h) (not_lt.2 hya)
    exact le_antisymm (hle j y hy) (not_lt.1 h1)
  obtain ⟨hC2, -⟩ := vStop_continuation_ode m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21
    P S hS Q hQ a ha0 hreg
  have hsf := vStop_smooth_fit m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ a ha0 hreg
  intro j
  exact MFIrrevC1.c1_glue (ha0 j) (hflat j) (hcont j) (hC2 j) (hsf j)
