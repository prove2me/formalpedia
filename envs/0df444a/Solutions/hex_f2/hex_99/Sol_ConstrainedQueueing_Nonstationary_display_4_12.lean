-- Prove2me | solution 1 for ConstrainedQueueing.Nonstationary.display_4_12
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:31:26.401859+00:00
-- url     : https://prove2.me/submissions/cec0495c-79c8-4053-8d27-c4a99d736cee

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace ConstrainedQueueing.Nonstationary

open MeasureTheory ProbabilityTheory Filter

/-- Display (4.12), proof of Theorem 4.1 (p. 1943): if the arrival vectors `A τ` (arrivals at the
`L` queues in slot `τ + 1`) are independent and identically distributed with integrable
components of means `a_l`, then for every `ε > 0` and every set `Q` of queues the partial sums of
`∑_{l∈Q} (A_l(τ) - a_l) + ε` tend to `+∞` almost surely. -/
theorem _root_.solution {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℕ → Ω → Fin L → ℕ) (hAmeas : ∀ t, Measurable (A t))
    (hindep : iIndepFun (fun t => A t) μ) (hident : ∀ t, IdentDistrib (A t) (A 0) μ μ)
    (hint : ∀ l, Integrable (fun ω => (A 0 ω l : ℝ)) μ)
    (a : Fin L → ℝ) (ha : ∀ l, a l = ∫ ω, (A 0 ω l : ℝ) ∂μ) (ε : ℝ) (hε : 0 < ε) :
    ∀ Q : Finset (Fin L), ∀ᵐ ω ∂μ,
      Tendsto (fun t => ∑ τ ∈ Finset.range t, (∑ l ∈ Q, ((A τ ω l : ℝ) - a l) + ε))
        atTop atTop  := by
  classical
  intro Q
  set g : (Fin L → ℕ) → ℝ := fun v => ∑ l ∈ Q, (v l : ℝ) with hg
  have hgm : Measurable g :=
    Finset.measurable_sum _ (fun l _ => (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp (measurable_pi_apply l))
  set X : ℕ → Ω → ℝ := fun τ ω => g (A τ ω) with hX
  have hXi : Integrable (X 0) μ := by
    show Integrable (fun ω => ∑ l ∈ Q, ((A 0 ω l : ℕ) : ℝ)) μ
    exact integrable_finset_sum _ (fun l _ => hint l)
  have hXind : Pairwise (fun i j => IndepFun (X i) (X j) μ) := by
    intro i j hij
    exact (hindep.indepFun hij).comp hgm hgm
  have hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i => (hident i).comp hgm
  have hmean : μ[X 0] = ∑ l ∈ Q, a l := by
    show ∫ ω, ∑ l ∈ Q, ((A 0 ω l : ℕ) : ℝ) ∂μ = _
    rw [integral_finset_sum _ (fun l _ => hint l)]
    exact Finset.sum_congr rfl (fun l _ => (ha l).symm)
  filter_upwards [ProbabilityTheory.strong_law_ae_real X hXi hXind hXid] with ω hω
  rw [hmean] at hω
  have key : ∀ t : ℕ, ∑ τ ∈ Finset.range t, (∑ l ∈ Q, ((A τ ω l : ℝ) - a l) + ε)
      = (t : ℝ) * (((∑ τ ∈ Finset.range t, X τ ω) / t) - ∑ l ∈ Q, a l + ε) := by
    intro t
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0; simp
    · have ht : (t : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      have e : ∀ τ, ∑ l ∈ Q, ((A τ ω l : ℝ) - a l) + ε = X τ ω - ∑ l ∈ Q, a l + ε := by
        intro τ
        simp only [hX, hg, Finset.sum_sub_distrib]
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
      simp only [hX, hg]
  have hlim : Filter.Tendsto (fun t : ℕ => (((∑ τ ∈ Finset.range t, X τ ω) / t) - ∑ l ∈ Q, a l + ε))
      Filter.atTop (nhds ε) := by
    have := (hω.sub_const (∑ l ∈ Q, a l)).add_const ε
    simpa using this
  have := Filter.Tendsto.atTop_mul_pos hε tendsto_natCast_atTop_atTop hlim
  exact this.congr (fun t => (key t).symm)


end ConstrainedQueueing.Nonstationary

