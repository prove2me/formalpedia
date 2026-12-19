-- Prove2me | solution 1 for InterdepComplexity.small_as_possible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:22:08.861651+00:00
-- url     : https://prove2.me/submissions/1ee3e679-8acf-42dc-8b20-35dbdbd837a4

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents
import Definitions.hex_6b.hex_27.Def_InterdepComplexity_SaP
import Definitions.hex_d3.hex_5d.Def_InterdepComplexity_SaPCost
import Definitions.hex_e8.hex_b0.Def_InterdepComplexity_ZaP

namespace InterdepComplexity.MinProof
open InterdepComplexity

/-- `x_1` is non-decreasing along `≺` for a truthful two-agent rule. -/
theorem mono_prec {k : ℕ} {σ : SignalOrders 2 k} {x : AllocRule 2 k}
    (hx : x ∈ truthfulPolytope σ) {a b : Profile 2 k} (h : Relation.TransGen (arc σ) a b) :
    x 0 a ≤ x 0 b := by
  obtain ⟨-, hsum, hmon⟩ := hx
  have harc : ∀ a b, arc σ a b → x 0 a ≤ x 0 b := by
    intro a b hab
    rcases hab with ⟨r, t, t', h, rfl, rfl⟩ | ⟨r, t, t', h, rfl, rfl⟩
    · exact hmon 0 r t t' h
    · have h1 := hmon 1 r t t' h
      have s1 := hsum (join 1 t r)
      have s2 := hsum (join 1 t' r)
      rw [Fin.sum_univ_two] at s1 s2
      linarith
  induction h with
  | single hab => exact harc _ _ hab
  | tail _ hbc ih => exact ih.trans (harc _ _ hbc)

instance {k : ℕ} (σ : SignalOrders 2 k) (s : Profile 2 k) :
    Nonempty {c : Profile 2 k // c = s ∨ Prec σ c s} := ⟨⟨s, Or.inl rfl⟩⟩

/-- The profile-wise ratio bound from a bound on the maximum. -/
theorem term_le {k : ℕ} (f : Profile 2 k → ℝ) {α : ℝ} (h : (⨆ s, f s) ≤ α) (s : Profile 2 k) :
    f s ≤ α :=
  (le_ciSup (Set.finite_range f).bddAbove s).trans h

theorem small {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)
    (hρ : ∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) (hmax : ∀ s, ρ 0 s = 1 ∨ ρ 1 s = 1)
    (α : ℝ) (hα : 1 ≤ α) :
    (∀ x ∈ truthfulPolytope σ, ratioV ρ x ≤ α → ∀ s, sapV α ρ σ s ≤ x 0 s) ∧
    (∀ x ∈ truthfulPolytope σ, ratioC ρ x ≤ α → ∀ s, sapC α ρ σ s ≤ x 0 s) ∧
    (∀ x ∈ detTruthful σ, ratioD ρ x ≤ α → ∀ s, zapV α ρ σ s ≤ x 0 s) := by
  have ha0 : 0 < 1 / α := by positivity
  have ha1 : 1 / α ≤ 1 := by rw [div_le_one (by linarith)]; exact hα
  -- profile facts for a truthful rule
  have hx01 : ∀ x ∈ truthfulPolytope σ, ∀ s, 0 ≤ x 0 s ∧ x 1 s = 1 - x 0 s ∧ x 0 s ≤ 1 := by
    intro x hx s
    obtain ⟨hnn, hsum, -⟩ := hx
    have := hsum s; rw [Fin.sum_univ_two] at this
    exact ⟨hnn 0 s, by linarith, by linarith [hnn 1 s]⟩
  have hpred : ∀ x ∈ truthfulPolytope σ, ∀ s c, (c = s ∨ Prec σ c s) → x 0 c ≤ x 0 s := by
    intro x hx s c hc
    rcases hc with rfl | hc
    · exact le_rfl
    · exact mono_prec hx hc.1
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hr s
    apply ciSup_le
    rintro ⟨c, hc⟩
    simp only
    split_ifs with h1
    · exact (hx01 x hx s).1
    · refine max_le (hx01 x hx s).1 ((?_ : lpV α ρ c ≤ x 0 c).trans (hpred x hx s c hc))
      obtain ⟨p0, e1, -⟩ := hx01 x hx c
      have hterm := term_le (fun s => 1 / ∑ i, x i s * ρ i s) hr c
      simp only [Fin.sum_univ_two, e1] at hterm
      have hu : ρ 1 c < 1 := lt_of_le_of_ne (hρ 1 c).2 h1
      have h0 : ρ 0 c = 1 := (hmax c).resolve_right h1
      rw [h0] at hterm
      have hy : 0 < x 0 c * 1 + (1 - x 0 c) * ρ 1 c := by nlinarith [(hρ 1 c).1]
      rw [div_le_iff₀ hy] at hterm
      unfold lpV
      rw [div_le_iff₀ (by linarith)]
      have : 1 / α ≤ x 0 c * 1 + (1 - x 0 c) * ρ 1 c := by
        rw [div_le_iff₀ (by linarith)]; linarith
      nlinarith
  · intro x hx hr s
    apply ciSup_le
    rintro ⟨c, hc⟩
    simp only
    split_ifs with h1
    · exact (hx01 x hx s).1
    · refine max_le (hx01 x hx s).1 ((?_ : lpC α ρ c ≤ x 0 c).trans (hpred x hx s c hc))
      obtain ⟨p0, e1, -⟩ := hx01 x hx c
      have hterm := term_le (fun s => ∑ i, x i s / ρ i s) hr c
      simp only [Fin.sum_univ_two, e1] at hterm
      have h0 : ρ 0 c = 1 := (hmax c).resolve_right h1
      rw [h0, div_one] at hterm
      have hB : 1 < 1 / ρ 1 c := by
        rw [lt_div_iff₀ (hρ 1 c).1]; linarith [lt_of_le_of_ne (hρ 1 c).2 h1]
      rw [div_eq_mul_one_div (1 - x 0 c)] at hterm
      unfold lpC
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  · intro x hx hr s
    unfold zapV
    split_ifs with hex
    · obtain ⟨c, hc, hcr⟩ := hex
      obtain ⟨hxT, hdet⟩ := hx
      have hc1 : x 0 c = 1 := by
        rcases hdet 0 c with h | h
        · exfalso
          obtain ⟨-, e1, -⟩ := hx01 x hxT c
          have hterm := term_le (fun s => 1 / ∑ i, x i s * ρ i s) hr c
          simp only [Fin.sum_univ_two, e1, h] at hterm
          simp only [zero_mul, sub_zero, one_mul, zero_add] at hterm
          rw [div_le_iff₀ (hρ 1 c).1] at hterm
          rw [lt_div_iff₀ (by linarith)] at hcr
          linarith
        · exact h
      rw [← hc1]; exact hpred x hxT s c hc
    · exact (hx01 x hx.1 s).1

end InterdepComplexity.MinProof

open InterdepComplexity in
theorem solution {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)
    (hρ : ∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) (hmax : ∀ s, ρ 0 s = 1 ∨ ρ 1 s = 1)
    (α : ℝ) (hα : 1 ≤ α) :
    (∀ x ∈ truthfulPolytope σ, ratioV ρ x ≤ α → ∀ s, sapV α ρ σ s ≤ x 0 s) ∧
    (∀ x ∈ truthfulPolytope σ, ratioC ρ x ≤ α → ∀ s, sapC α ρ σ s ≤ x 0 s) ∧
    (∀ x ∈ detTruthful σ, ratioD ρ x ≤ α → ∀ s, zapV α ρ σ s ≤ x 0 s) :=
  InterdepComplexity.MinProof.small ρ σ hρ hmax α hα
