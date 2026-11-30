-- Prove2me | solution 1 for GraphonCheeger.eq_4_136
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:55:40.631204+00:00
-- url     : https://prove2.me/submissions/c004fdfa-1117-4292-8fc0-69e3f6ba6ec3

import Definitions.hex_18.hex_0f.Def_GraphonCheeger_InWc
import Definitions.hex_88.hex_cb.Def_GraphonCheeger_stepGraphon
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory
namespace GraphonCheeger

/-- (4.136), Definition 4.28, p.48 (Janson, Lo, McDiarmid, Skeja, Skerman, *Graphon Colourings and Limits of Graph Partitions*,
arXiv:2610.38599 (held version, sha256 3d198813…)): for a graph `G` with `|G| = n`,
`W_G ∈ W_c` if and only if `d_min(G) = min_v d_v ≥ c n`.

**Formalization Note.** `0 < n`: the step graphon `W_G` of Example 2.4 is undefined for the
empty graph. `c ∈ [0, 1]` is the range of Definition 4.28. -/
theorem _root_.solution {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℝ)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    InWc volume (stepGraphon G) c ↔ ∀ v : Fin n, c * (n : ℝ) ≤ (G.degree v : ℝ)  := by
  classical
  haveI : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  have nR : (0:ℝ) < n := by exact_mod_cast hn
  have cellm : Measurable (GraphonCheeger.cell n) := by
    have : GraphonCheeger.cell n = fun x : unitInterval => GraphonCheeger.clampFin n ⌊(n : ℝ) * (x : ℝ)⌋₊ := rfl
    rw [this]
    exact (measurable_from_top (f := GraphonCheeger.clampFin n)).comp
      (Nat.measurable_floor.comp (measurable_subtype_coe.const_mul _))
  set S : Fin n → Set unitInterval := fun u => GraphonCheeger.cell n ⁻¹' {u} with hS
  have Sm : ∀ u, MeasurableSet (S u) := fun u => cellm (measurableSet_singleton u)
  -- each cell has measure at least one open interval
  have pos : ∀ u : Fin n, volume (S u) ≠ 0 := by
    intro u
    set a : ℝ := (u.1 : ℝ) / n with ha
    set b : ℝ := ((u.1 : ℝ) + 1) / n with hb
    have a0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) nR.le
    have b1 : b ≤ 1 := by
      rw [hb, div_le_one nR]; exact_mod_cast u.2
    have ab : a < b := by
      rw [ha, hb]; exact div_lt_div_of_pos_right (lt_add_one _) nR
    set l : unitInterval := ⟨a, a0, ab.le.trans b1⟩ with hl
    set r : unitInterval := ⟨b, a0.trans ab.le, b1⟩ with hr
    have sub : Set.Ioo l r ⊆ S u := by
      intro x hx
      have h1 : a < (x:ℝ) := hx.1
      have h2 : (x:ℝ) < b := hx.2
      rw [ha, div_lt_iff₀ nR] at h1
      rw [hb, lt_div_iff₀ nR] at h2
      have fl : ⌊(n : ℝ) * (x : ℝ)⌋₊ = u.1 := by
        rw [Nat.floor_eq_iff (mul_nonneg nR.le x.2.1)]
        constructor <;> linarith
      show GraphonCheeger.cell n x = u
      apply Fin.ext
      show min ⌊(n : ℝ) * (x : ℝ)⌋₊ (n - 1) = u.1
      rw [fl]; have := u.2; omega
    have vp : volume (Set.Ioo l r) ≠ 0 := by
      rw [unitInterval.volume_Ioo]
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact sub_pos.2 ab
    exact fun h => vp (measure_mono_null sub h)
  -- each cell has measure exactly 1/n
  have le : ∀ u : Fin n, volume (S u) ≤ ENNReal.ofReal (1/n) := by
    intro u
    set a : ℝ := (u.1 : ℝ) / n with ha
    set b : ℝ := ((u.1 : ℝ) + 1) / n with hb
    have a0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) nR.le
    have b1 : b ≤ 1 := by
      rw [hb, div_le_one nR]; exact_mod_cast u.2
    have ab : a < b := by
      rw [ha, hb]; exact div_lt_div_of_pos_right (lt_add_one _) nR
    set l : unitInterval := ⟨a, a0, ab.le.trans b1⟩ with hl
    set r : unitInterval := ⟨b, a0.trans ab.le, b1⟩ with hr
    have sub : S u ⊆ Set.Icc l r := by
      intro x hx
      have e : GraphonCheeger.cell n x = u := hx
      have e' : min ⌊(n : ℝ) * (x : ℝ)⌋₊ (n - 1) = u.1 := congrArg Fin.val e
      have nx0 : 0 ≤ (n:ℝ) * x := mul_nonneg nR.le x.2.1
      have lo : (u.1:ℝ) ≤ (n:ℝ) * x := by
        have : u.1 ≤ ⌊(n : ℝ) * (x : ℝ)⌋₊ := by rw [← e']; exact min_le_left _ _
        exact (Nat.cast_le.2 this).trans (Nat.floor_le nx0)
      have hi : (n:ℝ) * x ≤ (u.1:ℝ) + 1 := by
        by_cases h : ⌊(n : ℝ) * (x : ℝ)⌋₊ ≤ n - 1
        · rw [min_eq_left h] at e'
          have := Nat.lt_floor_add_one ((n:ℝ) * x)
          rw [e'] at this
          exact this.le
        · rw [min_eq_right (not_le.1 h).le] at e'
          have : (u.1:ℝ) + 1 = n := by
            have : u.1 + 1 = n := by omega
            exact_mod_cast this
          rw [this]
          exact mul_le_of_le_one_right nR.le x.2.2
      constructor
      · show a ≤ (x:ℝ)
        rw [ha, div_le_iff₀ nR]; linarith
      · show (x:ℝ) ≤ b
        rw [hb, le_div_iff₀ nR]; linarith
    refine (measure_mono sub).trans (le_of_eq ?_)
    rw [unitInterval.volume_Icc]
    congr 1
    show b - a = 1/n
    rw [ha, hb]; ring
  have tot : ∑ u, volume (S u) = 1 := by
    have h := sum_measure_preimage_singleton (μ := (volume : Measure unitInterval)) (Finset.univ : Finset (Fin n)) (f := GraphonCheeger.cell n) (fun u _ => Sm u)
    rw [Finset.coe_univ, Set.preimage_univ, measure_univ] at h
    exact h
  have eqv : ∀ u : Fin n, (volume (S u)).toReal = 1/n := by
    have fin : ∀ u, volume (S u) ≠ ⊤ := fun u => measure_ne_top _ _
    have lr : ∀ u, (volume (S u)).toReal ≤ 1/n := by
      intro u
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le u)
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have s : ∑ u, (volume (S u)).toReal = ∑ _u : Fin n, (1/n : ℝ) := by
      rw [← ENNReal.toReal_sum (fun u _ => fin u), tot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.toReal_one, mul_one_div_cancel nR.ne']
    intro u
    exact (Finset.sum_eq_sum_iff_of_le (fun u _ => lr u)).1 s u (Finset.mem_univ u)
  have deg : ∀ x, GraphonCheeger.degFun volume (GraphonCheeger.stepGraphon G) x = (G.degree (GraphonCheeger.cell n x) : ℝ) / n := by
    intro x
    unfold GraphonCheeger.degFun
    have e : (fun y => GraphonCheeger.stepGraphon G x y)
        = fun y => ∑ v ∈ G.neighborFinset (GraphonCheeger.cell n x), (S v).indicator (fun _ => (1:ℝ)) y := by
      funext y
      unfold GraphonCheeger.stepGraphon
      rw [dif_pos hn]
      have t : ∀ v, (S v).indicator (fun _ => (1:ℝ)) y = if GraphonCheeger.cell n y = v then 1 else 0 := by
        intro v
        rw [Set.indicator_apply]
        exact if_congr Iff.rfl rfl rfl
      simp only [t, Finset.sum_ite_eq, SimpleGraph.mem_neighborFinset]
    rw [e, integral_finsetSum _ (fun v _ => (integrable_const (1:ℝ)).indicator (Sm v))]
    have t : ∀ v, ∫ y, (S v).indicator (fun _ => (1:ℝ)) y = 1/n := by
      intro v
      rw [integral_indicator (Sm v), setIntegral_const, smul_eq_mul, mul_one]
      exact eqv v
    rw [Finset.sum_congr rfl (fun v _ => t v), Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    ring
  show (∀ᵐ x ∂(volume : Measure unitInterval), c ≤ GraphonCheeger.degFun volume (GraphonCheeger.stepGraphon G) x) ↔ _
  simp only [deg]
  constructor
  · intro h v
    by_contra hc'
    have bad : S v ⊆ {x | ¬ c ≤ (G.degree (GraphonCheeger.cell n x) : ℝ) / n} := by
      intro x hx
      have e : GraphonCheeger.cell n x = v := hx
      show ¬ _
      rw [e, le_div_iff₀ nR]
      exact hc'
    exact pos v (measure_mono_null bad (ae_iff.1 h))
  · intro h
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [le_div_iff₀ nR]
    exact h _


end GraphonCheeger

