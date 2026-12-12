-- Prove2me | solution 1 for FiniteEnergyPlane.exists_continuousOn_endExtension_of_isNondegenerateEnd
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-12T17:12:17.281624+00:00
-- url     : https://prove2.me/submissions/07c67a4d-9544-4ad7-af42-702310f810c4

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj



namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped Real

/-- A nondegenerate end extends continuously to the puncture in polar coordinates. Let `H` be a
strictly star-shaped level, `u` continuous and nonvanishing on the punctured closed disk of radius
`r > 0` about `z`, and asymptotic along `cylEndAt z` to the orbit `Q` with sign `ε` in the sense of
`IsNondegenerateEnd`. Then the map
`(ρ, t) ↦ (aCoord H (u (cwLoop z ρ t)) + ε T log ρ / (2π), proj H (u (cwLoop z ρ t)))`, `0 < ρ ≤ r`,
agrees with a function that is continuous on `[0, r] × ℝ`. -/
theorem exists_continuousOn_endExtension_of_isNondegenerateEnd_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V n) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hu : ContinuousOn u (closedBall z r \ {z})) (hu0 : ∀ w ∈ closedBall z r \ {z}, u w ≠ 0)
    (Q : ReebOrbit H) (ε : ℝ) (hQ : IsNondegenerateEnd H u (cylEndAt z) Q ε) :
    ∃ g : ℝ × ℝ → ℝ × V n, ContinuousOn g (Icc 0 r ×ˢ univ) ∧
      ∀ ρ ∈ Ioc 0 r, ∀ t : ℝ, g (ρ, t) =
        (aCoord H (u (cwLoop z ρ t)) + ε * Q.T * Real.log ρ / (2 * π),
          proj H (u (cwLoop z ρ t))) := by
  obtain ⟨d, c, b, hb, hA, hW⟩ := hQ
  have hxc : Continuous fun t : ℝ => Q.x (ε * Q.T * t + c) :=
    (continuous_iff_continuousAt.2 fun τ => (Q.hasDerivAt τ).continuousAt).comp (by fun_prop)
  have hdist : ∀ ρ t : ℝ, dist (cwLoop z ρ t) z = |ρ| := by
    intro ρ t
    rw [dist_eq_norm, cwLoop, add_sub_cancel_left, norm_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hmaps : ∀ q : ℝ × ℝ, 0 < q.1 → q.1 ≤ r → cwLoop z q.1 q.2 ∈ closedBall z r \ {z} := by
    intro q hq hqr
    refine ⟨?_, fun h => ?_⟩
    · rw [mem_closedBall, hdist, abs_of_pos hq]; exact hqr
    · have := hdist q.1 q.2
      rw [Set.mem_singleton_iff.1 h, dist_self, abs_of_pos hq] at this
      exact hq.ne' this.symm
  have hcw : Continuous fun q : ℝ × ℝ => cwLoop z q.1 q.2 := by unfold cwLoop; fun_prop
  let h : ℝ × ℝ → ℝ × V n := fun q =>
    (aCoord H (u (cwLoop z q.1 q.2)) + ε * Q.T * Real.log q.1 / (2 * π),
      proj H (u (cwLoop z q.1 q.2)))
  let g : ℝ × ℝ → ℝ × V n := fun q =>
    if q.1 = 0 then (d, Q.x (ε * Q.T * q.2 + c)) else h q
  refine ⟨g, ?_, fun ρ hρ t => by simp only [g, h, if_neg hρ.1.ne']⟩
  intro p hp
  by_cases h0 : p.1 = 0
  · rw [Metric.continuousWithinAt_iff]
    intro e he
    obtain ⟨s₀, hs₀⟩ := hA (e / 2) (half_pos he)
    obtain ⟨s₁, hs₁⟩ := hW (e / 2) (half_pos he)
    obtain ⟨η₂, hη₂, hη₂'⟩ := Metric.continuous_iff.1 hxc p.2 (e / 2) (half_pos he)
    set s₂ := max (max s₀ s₁) 0 with hs₂
    refine ⟨min (Real.exp (-(2 * π * s₂))) η₂, lt_min (Real.exp_pos _) hη₂, fun q hq hqd => ?_⟩
    rw [Prod.dist_eq] at hqd
    have hq1 : dist q.1 p.1 < Real.exp (-(2 * π * s₂)) :=
      (le_max_left _ _).trans_lt (hqd.trans_le (min_le_left _ _))
    have hq2 : dist q.2 p.2 < η₂ := (le_max_right _ _).trans_lt (hqd.trans_le (min_le_right _ _))
    rw [h0, Real.dist_eq, sub_zero] at hq1
    have hx2 := hη₂' q.2 hq2
    have hgp : g p = (d, Q.x (ε * Q.T * p.2 + c)) := if_pos h0
    rw [hgp]
    by_cases hq0 : q.1 = 0
    · have hgq : g q = (d, Q.x (ε * Q.T * q.2 + c)) := if_pos hq0
      rw [hgq, Prod.dist_eq, dist_self]
      exact max_lt he (by linarith)
    · have hqpos : 0 < q.1 := lt_of_le_of_ne hq.1.1 (Ne.symm hq0)
      have hgq : g q = h q := if_neg hq0
      rw [hgq]
      set s := -Real.log q.1 / (2 * π) with hsdef
      have hexp : Real.exp (-(2 * π * s)) = q.1 := by
        rw [hsdef, show -(2 * π * (-Real.log q.1 / (2 * π))) = Real.log q.1 by field_simp]
        exact Real.exp_log hqpos
      have hs : s₂ < s := by
        have hlog : Real.log q.1 < -(2 * π * s₂) := by
          rw [Real.log_lt_iff_lt_exp hqpos]; rwa [abs_of_pos hqpos] at hq1
        rw [hsdef, lt_div_iff₀ (by positivity)]; linarith
      have hs0 : s₀ ≤ s := by
        have := (le_max_left s₀ s₁).trans (le_max_left _ (0 : ℝ)); linarith
      have hs1 : s₁ ≤ s := by
        have := (le_max_right s₀ s₁).trans (le_max_left _ (0 : ℝ)); linarith
      have hsnn : 0 ≤ s := by have := le_max_right (max s₀ s₁) (0 : ℝ); linarith
      have hc : cylEndAt z s q.2 = cwLoop z q.1 q.2 := by rw [cylEndAt, hexp]
      have hA' := hs₀ s hs0 q.2
      have hW' := hs₁ s hs1 q.2
      simp only [endA, endW, hc] at hA' hW'
      have hlin : ε * Q.T * Real.log q.1 / (2 * π) = -(ε * Q.T * s) := by
        rw [hsdef]; field_simp
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · show dist (aCoord H (u (cwLoop z q.1 q.2)) + ε * Q.T * Real.log q.1 / (2 * π)) d < e
        rw [hlin, Real.dist_eq]
        rw [Real.norm_eq_abs] at hA'
        have : aCoord H (u (cwLoop z q.1 q.2)) + -(ε * Q.T * s) - d =
            aCoord H (u (cwLoop z q.1 q.2)) - ε * Q.T * s - d := by ring
        rw [this]; linarith
      · show dist (proj H (u (cwLoop z q.1 q.2))) (Q.x (ε * Q.T * p.2 + c)) < e
        have h1 : 1 ≤ Real.exp (b * s) := Real.one_le_exp (mul_nonneg hb.le hsnn)
        have h2 : ‖proj H (u (cwLoop z q.1 q.2)) - Q.x (ε * Q.T * q.2 + c)‖ ≤ e / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hW'
          exact (le_mul_of_one_le_left (norm_nonneg _) h1).trans hW'
        calc dist (proj H (u (cwLoop z q.1 q.2))) (Q.x (ε * Q.T * p.2 + c))
            ≤ dist (proj H (u (cwLoop z q.1 q.2))) (Q.x (ε * Q.T * q.2 + c)) +
              dist (Q.x (ε * Q.T * q.2 + c)) (Q.x (ε * Q.T * p.2 + c)) := dist_triangle _ _ _
          _ < e / 2 + e / 2 := by rw [dist_eq_norm]; exact add_lt_add_of_le_of_lt h2 hx2
          _ = e := by ring
  · have hpos : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm h0)
    have hU : (Prod.fst ⁻¹' Ioi (0 : ℝ) : Set (ℝ × ℝ)) ∈ 𝓝 p :=
      (continuous_fst.isOpen_preimage _ isOpen_Ioi).mem_nhds hpos
    rw [← continuousWithinAt_inter hU]
    have hu' : ContinuousWithinAt (fun q : ℝ × ℝ => u (cwLoop z q.1 q.2))
        (Icc 0 r ×ˢ univ ∩ Prod.fst ⁻¹' Ioi 0) p :=
      ContinuousWithinAt.comp (f := fun q : ℝ × ℝ => cwLoop z q.1 q.2) (g := u)
        (hu _ (hmaps p hpos hp.1.2)) hcw.continuousWithinAt
        (fun q hq => hmaps q hq.2 hq.1.1.2)
    have hne : u (cwLoop z p.1 p.2) ≠ 0 := hu0 _ (hmaps p hpos hp.1.2)
    have hh : ContinuousWithinAt h (Icc 0 r ×ˢ univ ∩ Prod.fst ⁻¹' Ioi 0) p := by
      refine ContinuousWithinAt.prodMk ?_ ?_
      · refine (ContinuousAt.comp_continuousWithinAt (g := aCoord H)
          (f := fun q : ℝ × ℝ => u (cwLoop z q.1 q.2))
          (contDiffAt_aCoord_proj H hH _ hne).1.continuousAt hu').add ?_
        refine ContinuousWithinAt.div_const ?_ _
        exact continuousWithinAt_const.mul
          ((Real.continuousAt_log hpos.ne').comp_continuousWithinAt continuous_fst.continuousWithinAt)
      · exact ContinuousAt.comp_continuousWithinAt (g := proj H)
          (f := fun q : ℝ × ℝ => u (cwLoop z q.1 q.2))
          (contDiffAt_aCoord_proj H hH _ hne).2.continuousAt hu'
    exact hh.congr (fun q hq => if_neg (ne_of_gt hq.2)) (if_neg h0)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set
open scoped Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V n) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hu : ContinuousOn u (closedBall z r \ {z})) (hu0 : ∀ w ∈ closedBall z r \ {z}, u w ≠ 0)
    (Q : ReebOrbit H) (ε : ℝ) (hQ : IsNondegenerateEnd H u (cylEndAt z) Q ε) :
    ∃ g : ℝ × ℝ → ℝ × V n, ContinuousOn g (Icc 0 r ×ˢ univ) ∧
      ∀ ρ ∈ Ioc 0 r, ∀ t : ℝ, g (ρ, t) =
        (aCoord H (u (cwLoop z ρ t)) + ε * Q.T * Real.log ρ / (2 * π),
          proj H (u (cwLoop z ρ t))) :=
  exists_continuousOn_endExtension_of_isNondegenerateEnd_aux H hH u z hr hu hu0 Q ε hQ
