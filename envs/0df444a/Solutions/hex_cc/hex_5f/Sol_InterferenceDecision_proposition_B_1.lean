-- Prove2me | solution 1 for InterferenceDecision.proposition_B_1
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:23:54.528486+00:00
-- url     : https://prove2.me/submissions/c25b70bc-250f-49f4-8ebc-22daa2a6c47f

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace CEx
open InterferenceDecision

/-- The counterexample platform: `K = 1`, `λ = 1`, `τ = (0, 1)`, `p₀ = (1/2, 0)`, `p₁ = (1, 0)`. -/
noncomputable def P : Platform 1 where
  lam := 1
  p0 := ![1 / 2, 0]
  p1 := ![1, 0]
  tau := ![0, 1]

theorem valid : P.Valid := by
  refine ⟨le_rfl, by simp [P], ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [P]
  · simp [P]
  · intro k; fin_cases k <;> simp [P] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [P]
  · simp [P]
  · intro k; fin_cases k <;> simp [P]
  · simp [P]
  · intro k hk; fin_cases k
    · exact absurd rfl hk
    · simp [P]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [P]

theorem strictlyPositive : P.StrictlyPositive := by
  refine ⟨?_, ⟨0, ?_⟩⟩
  · intro k; fin_cases k <;> simp [P] <;> norm_num
  · simp [P]; norm_num

/-- Generic: for `K = 1` with birth rate `b₀ > 0` at state 0 and death rate `t₁ > 0` at state 1,
the stationary law is `(t₁/(b₀+t₁), b₀/(b₀+t₁))`. -/
theorem stat_two (b tau : Fin 2 → ℝ) (hb : 0 < b 0) (ht : 0 < tau 1) :
    ctmcStationary b tau = ![tau 1 / (b 0 + tau 1), b 0 / (b 0 + tau 1)] := by
  have hne : b 0 + tau 1 ≠ 0 := by positivity
  have key : ∀ π : Fin 2 → ℝ,
      ((∀ k', ∑ k, π k * bdGenerator b tau k k' = 0) ∧ ∑ k, π k = 1) ↔
        π = ![tau 1 / (b 0 + tau 1), b 0 / (b 0 + tau 1)] := by
    intro π
    simp only [Fin.sum_univ_two, bdGenerator]
    simp
    constructor
    · rintro ⟨⟨h0, h1⟩, hs⟩
      funext k; fin_cases k
      · simp; field_simp; linear_combination -h0 + tau 1 * hs
      · simp; field_simp; linear_combination h0 + b 0 * hs
    · rintro rfl
      simp
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> field_simp <;> ring
  unfold ctmcStationary
  have hex : ∃! π : Fin 2 → ℝ,
      (∀ k', ∑ k, π k * bdGenerator b tau k k' = 0) ∧ ∑ k, π k = 1 :=
    ⟨_, (key _).2 rfl, fun y hy => (key y).1 hy⟩
  rw [dif_pos hex]
  exact (key _).1 hex.exists.choose_spec

theorem piZ_true : P.piZ true = ![1 / 2, 1 / 2] := by
  unfold Platform.piZ
  rw [stat_two _ _ (by simp [P, Platform.p]) (by simp [P])]
  funext k; fin_cases k <;> simp [P, Platform.p] <;> norm_num

/-- After a treated customer, the next customer sees `(s/2, s/2)` with `s` the total mass. -/
theorem stepLaw_true (ν : Fin 2 → ℝ) : P.stepLaw true ν = ![(ν 0 + ν 1) / 2, (ν 0 + ν 1) / 2] := by
  funext k'
  fin_cases k' <;>
    simp [Platform.stepLaw, Platform.bookStep, Platform.interKernel, Fin.sum_univ_two, P,
      Platform.p, Finset.prod_filter, Fin.prod_univ_two] <;> norm_num <;> ring

theorem stepLaw_sum (z : Bool) (ν : Fin 2 → ℝ) : ∑ k, P.stepLaw z ν k = ν 0 + ν 1 := by
  cases z <;>
    simp [Platform.stepLaw, Platform.bookStep, Platform.interKernel, Fin.sum_univ_two, P,
      Platform.p, Finset.prod_filter, Fin.prod_univ_two] <;> norm_num <;> ring

theorem not_stochDom_self (ν : Fin 2 → ℝ) : ¬ StochDom ν ν := by
  rintro ⟨-, k, hk⟩; exact lt_irrefl _ hk

theorem lawSeen_two (ν : Fin 2 → ℝ) (ζ : ℕ → Bool) (h1 : ζ 1 = true) :
    P.lawSeen ν ζ 2 = ![(ν 0 + ν 1) / 2, (ν 0 + ν 1) / 2] := by
  show P.stepLaw (ζ 1) (P.stepLaw (ζ 0) ν) = _
  rw [h1, stepLaw_true]
  have := stepLaw_sum (ζ 0) ν
  rw [Fin.sum_univ_two] at this
  rw [this]

theorem piZ_false_sum : P.piZ false 0 + P.piZ false 1 = 1 := by
  unfold Platform.piZ
  rw [stat_two _ _ (by simp [P, Platform.p]) (by simp [P])]
  simp [P, Platform.p]; norm_num

end CEx

open InterferenceDecision

theorem solution : ¬ (∀ {K : ℕ} (P : Platform K) (hP : P.Valid) (hpos : P.StrictlyPositive)
    (ν₁ : Fin (K + 1) → ℝ) (hν₁ : IsProbVec ν₁), ((∀ k, 0 < ν₁ k) → ∀ i : ℕ, 1 ≤ i →
      StochDom (P.lawSeen ν₁ (fun _ => true) i) (P.lawSeen ν₁ (fun _ => false) i)) ∧
    (∀ (N : ℕ) (Z : Fin N → Bool), 0 < nCtrl Z → 0 < nTreat Z → ∀ i : ℕ, i < N →
      P.lawSeen ν₁ (extendAssign Z) i = P.lawSeen ν₁ (fun _ => true) i ∨
      P.lawSeen ν₁ (extendAssign Z) i = P.lawSeen ν₁ (fun _ => false) i ∨
      (StochDom (P.lawSeen ν₁ (extendAssign Z) i) (P.lawSeen ν₁ (fun _ => false) i) ∧
        StochDom (P.lawSeen ν₁ (fun _ => true) i) (P.lawSeen ν₁ (extendAssign Z) i))) ∧
    ((∀ k, 0 < ν₁ k) → ∀ (N : ℕ) (Z : Fin N → Bool),
      (∃ j : Fin N, (j : ℕ) + 1 < N ∧ Z j = true) →
      (∃ j : Fin N, (j : ℕ) + 1 < N ∧ Z j = false) →
      ∃ i : ℕ, i < N ∧ ∀ j : ℕ, i ≤ j → j < N →
        StochDom (P.lawSeen ν₁ (extendAssign Z) j) (P.lawSeen ν₁ (fun _ => false) j) ∧
          StochDom (P.lawSeen ν₁ (fun _ => true) j) (P.lawSeen ν₁ (extendAssign Z) j))) := by
  intro H
  have hν : IsProbVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k <;> simp <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
  have h3 := (H CEx.P CEx.valid CEx.strictlyPositive ![1 / 2, 1 / 2] hν).2.2
    (fun k => by fin_cases k <;> simp <;> norm_num) 3 ![false, true, false]
    ⟨1, by norm_num, rfl⟩ ⟨0, by norm_num, rfl⟩
  obtain ⟨i, hi, hall⟩ := h3
  have h := (hall 2 (by omega) (by norm_num)).2
  rw [CEx.lawSeen_two _ _ rfl, CEx.lawSeen_two _ _ (by simp [extendAssign])] at h
  exact CEx.not_stochDom_self _ h
