-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.likelihood_worst_case_reachable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:33:17.753158+00:00
-- url     : https://prove2.me/submissions/6473b9ea-e039-47b7-a542-960f077b15ba

import Mathlib
import Theorems.hex_7e.hex_1e.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_bisection
import Theorems.hex_5c.hex_06.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_bracket_upper
import Theorems.hex_48.hex_43.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_bracket_lower

open RobustOpt2009.RobustMDP.RobustDP in
theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hnc : ∃ j k, v j ≠ v k) :
    ∃ μ, (∀ j, v j < μ) ∧
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
          {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧ ∑ j, q j * Real.log (q j / p j) ≤ ρ})
        (μ - 1 / ∑ k, q k / (μ - v k)) := by
  obtain ⟨j', k', hjk⟩ := hnc
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j', Finset.mem_univ _⟩
  obtain ⟨jmax, -, hmax⟩ := Finset.exists_max_image Finset.univ v hne
  obtain ⟨jmin, -, hmin⟩ := Finset.exists_min_image Finset.univ v hne
  set a := v jmin
  set b := v jmax
  have hmax' : ∀ j, v j ≤ b := fun j => hmax j (Finset.mem_univ _)
  have hmin' : ∀ j, a ≤ v j := fun j => hmin j (Finset.mem_univ _)
  have hab : a < b := by
    by_contra h
    push Not at h
    apply hjk
    have h1 := hmax' j'; have h2 := hmin' j'; have h3 := hmax' k'; have h4 := hmin' k'
    linarith
  -- left end
  have hqle : q jmax ≤ 1 := by
    rw [← hq.2]
    exact Finset.single_le_sum (f := q) (fun k _ => (hqpos k).le) (Finset.mem_univ jmax)
  have hlogq : Real.log (q jmax) ≤ 0 := Real.log_nonpos (hqpos jmax).le hqle
  set c := (ρ - Real.log (q jmax)) / q jmin with hc
  have hcpos : 0 < c := div_pos (by linarith) (hqpos jmin)
  have hEc : 0 < Real.exp c - 1 := by linarith [Real.add_one_lt_exp hcpos.ne']
  set d := (b - a) / (Real.exp c - 1) with hd
  have hdpos : 0 < d := div_pos (by linarith) hEc
  set μ₁ := b + d with hμ₁
  have hlow := likelihood_bracket_lower q hq hqpos v jmax jmin hmax' μ₁ (by linarith)
  have hratio1 : (μ₁ - a) / (μ₁ - b) = Real.exp c := by
    have hba : b - a ≠ 0 := by linarith
    rw [hμ₁, hd]; field_simp [hba, hEc.ne']; ring
  rw [hratio1, Real.log_exp] at hlow
  have hlowρ : Real.log (q jmax) + q jmin * c = ρ := by
    rw [hc]; field_simp [(hqpos jmin).ne']; ring
  rw [hlowρ] at hlow
  -- right end
  set E := Real.exp ρ with hE
  have hE1 : 0 < E - 1 := by linarith [Real.add_one_lt_exp hρ.ne']
  set m₀ := b + (b - a) / (E - 1) with hm₀
  have hm0 : (E - 1) * (m₀ - b) = b - a := by
    rw [hm₀]; field_simp [hE1.ne']; ring
  set μ₂ := max μ₁ m₀ with hμ₂
  have hμ₂b : b < μ₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hup := likelihood_bracket_upper q hq hqpos v a b μ₂ hmin' hmax' hμ₂b
  have hratio2 : Real.log ((μ₂ - a) / (μ₂ - b)) ≤ ρ := by
    rw [Real.log_le_iff_le_exp (div_pos (by linarith) (by linarith))]
    rw [div_le_iff₀ (by linarith)]
    have : m₀ ≤ μ₂ := le_max_right _ _
    nlinarith
  obtain ⟨μ, hm, hgr⟩ := likelihood_bisection q hq hqpos v μ₁ μ₂ ρ
    (fun j => by linarith [hmax' j]) (le_max_left _ _) (hup.trans hratio2) hlow
  exact ⟨μ, fun j => by linarith [hmax' j, hm.1], hgr⟩
