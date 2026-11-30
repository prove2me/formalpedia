-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:48:23.56213+00:00
-- url     : https://prove2.me/submissions/84d9aa51-394f-4af5-924a-4c55e73023af

import Mathlib
import Definitions.hex_09.hex_67.Def_ConsumerMenuComplexity_Independent_Mechanisms
open MeasureTheory

namespace ConsumerMenuComplexity.Independent
namespace ElemAux31

noncomputable def C (μ : Measure TypeSpace) (cost : Fin 2 → ℝ) (M : Mechanism) : ℝ :=
  cost 0 * supply μ M 0 + cost 1 * supply μ M 1

lemma lag_eq (μ : Measure TypeSpace) (cost : Fin 2 → ℝ) (M : Mechanism) :
    lagrangian μ cost M = expectedUtility μ M - (C μ cost M : EReal) := rfl

lemma eu_nonneg (μ : Measure TypeSpace) (M : Mechanism) : 0 ≤ expectedUtility μ M :=
  EReal.coe_ennreal_nonneg _

/-- If the Lagrangian is bounded above by a real, the expected utility is a real. -/
lemma eu_real (μ : Measure TypeSpace) (cost : Fin 2 → ℝ) (M : Mechanism) (l : ℝ)
    (h : lagrangian μ cost M ≤ (l : EReal)) :
    expectedUtility μ M = ((expectedUtility μ M).toReal : EReal) := by
  have hne : expectedUtility μ M ≠ ⊤ := by
    intro htop
    rw [lag_eq, htop, EReal.top_sub_coe] at h
    exact absurd h (by simp)
  have hbot : expectedUtility μ M ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) (eu_nonneg μ M)
  exact (EReal.coe_toReal hne hbot).symm

lemma supply_bounds (μ : Measure TypeSpace) [IsProbabilityMeasure μ] (M : Mechanism)
    (hM : Admissible M) (i : Fin 2) : 0 ≤ supply μ M i ∧ supply μ M i ≤ 1 := by
  constructor
  · exact integral_nonneg (fun v => (hM.1 v i).1)
  · have := integral_mono_of_nonneg (μ := μ) (f := fun v => M.q v i) (g := fun _ => (1:ℝ))
      (Filter.Eventually.of_forall (fun v => (hM.1 v i).1)) (integrable_const 1)
      (Filter.Eventually.of_forall (fun v => (hM.1 v i).2))
    simpa [supply] using this

end ElemAux31
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.ElemAux31

theorem solution (μ : Measure TypeSpace) [IsProbabilityMeasure μ]
    (cost : Fin 2 → ℝ) (hcost : ∀ i, 0 < cost i) (Mstar : Mechanism)
    (hmax : LOptimal μ cost Mstar)
    (hfinite : ∃ l : ℝ, lagrangian μ cost Mstar = (l : EReal)) :
    ValidCaps (supply μ Mstar) ∧ UtilityOptimal μ (supply μ Mstar) Mstar ∧
    (∀ M : Mechanism, UtilityOptimal μ (supply μ Mstar) M →
      LOptimal μ cost M ∧ ∀ i, supply μ M i = supply μ Mstar i) := by
  obtain ⟨l, hl⟩ := hfinite
  have hc0 := hcost 0; have hc1 := hcost 1
  -- real form of the expected utility of every competitor
  have hreal : ∀ N, Admissible N → expectedUtility μ N = ((expectedUtility μ N).toReal : EReal) :=
    fun N hN => eu_real μ cost N l (hl ▸ hmax.2 N hN)
  have hlagR : ∀ N, Admissible N →
      lagrangian μ cost N = (((expectedUtility μ N).toReal - C μ cost N : ℝ) : EReal) := by
    intro N hN; rw [lag_eq]; nth_rw 1 [hreal N hN]; rw [← EReal.coe_sub]
  have hLle : ∀ N, Admissible N →
      (expectedUtility μ N).toReal - C μ cost N ≤ (expectedUtility μ Mstar).toReal - C μ cost Mstar := by
    intro N hN
    have := hmax.2 N hN
    rw [hlagR N hN, hlagR Mstar hmax.1] at this
    exact_mod_cast this
  have hCle : ∀ N, MeetsCaps μ (supply μ Mstar) N → C μ cost N ≤ C μ cost Mstar := by
    intro N hN
    unfold C
    have := hN 0; have := hN 1
    nlinarith
  have hUO : UtilityOptimal μ (supply μ Mstar) Mstar := by
    refine ⟨hmax.1, fun i => le_rfl, fun N hN hcap => ?_⟩
    rw [hreal N hN, hreal Mstar hmax.1]
    have := hLle N hN; have := hCle N hcap
    exact_mod_cast (by linarith)
  refine ⟨fun i => supply_bounds μ Mstar hmax.1 i, hUO, fun M hM => ?_⟩
  obtain ⟨hMa, hMcap, hMopt⟩ := hM
  have h1 := hMopt Mstar hmax.1 (fun i => le_rfl)
  have h2 := hUO.2.2 M hMa hMcap
  rw [hreal M hMa, hreal Mstar hmax.1] at h1 h2
  have h1' : (expectedUtility μ Mstar).toReal ≤ (expectedUtility μ M).toReal := by exact_mod_cast h1
  have h2' : (expectedUtility μ M).toReal ≤ (expectedUtility μ Mstar).toReal := by exact_mod_cast h2
  have hCM := hCle M hMcap
  have hLM := hLle M hMa
  refine ⟨⟨hMa, fun N hN => ?_⟩, ?_⟩
  · rw [hlagR N hN, hlagR M hMa]
    have := hLle N hN
    exact_mod_cast (by linarith)
  · -- C M = C Mstar, hence supplies agree
    have hCeq : C μ cost M = C μ cost Mstar := by linarith
    unfold C at hCeq
    have a0 := hMcap 0; have a1 := hMcap 1
    have e0 : supply μ M 0 = supply μ Mstar 0 := by nlinarith
    have e1 : supply μ M 1 = supply μ Mstar 1 := by nlinarith
    intro i; fin_cases i
    · exact e0
    · exact e1
