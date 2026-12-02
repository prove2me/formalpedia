-- Prove2me | solution 1 for PoSUndirected.theorem_3_1_pos_lower_bound
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-02T13:24:38.708322+00:00
-- url     : https://prove2.me/submissions/b9358076-35d2-4d0b-99be-2cb7bc9100a9

import Definitions.hex_03.hex_6e.Def_PoSUndirected_ndGame

open CongestionPoA.AsymSum PriceOfStability.Harmonic

/-- Section 2, p. 2 (PDF p. 4): the cost of a network is nonnegative,
since it is the sum of positive costs over its used edges. -/
private theorem designCost_nonneg_of_positive {E : Type} [Fintype E] [DecidableEq E]
    (c : E → ℚ) (hc : ∀ e, 0 < c e) (P : E → Finset E) :
    0 ≤ designCost (fun e _ => (c e : ℝ)) P := by
  unfold designCost
  apply Finset.sum_nonneg
  intro e _
  change 0 ≤ (c e : ℝ)
  exact_mod_cast (hc e).le

theorem solution : ¬ (∀ (ε : ℝ), 0 < ε →
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (ends : E → Sym2 V) (c : E → ℚ),
      (∀ e, ¬ (ends e).IsDiag) ∧ (∀ e, 0 < c e) ∧
      (∀ A : E → Finset E,
        IsPureNash (PoSUndirected.ownerGame ends (fun e => (c e : ℝ))) A ↔ A = fun e => {e}) ∧
      ∀ P : E → Finset E, IsProfile (PoSUndirected.ownerGame ends (fun e => (c e : ℝ))) P →
        ((7808358178989 / 3195649632469 : ℝ) - ε) * designCost (fun e _ => (c e : ℝ)) P <
          designCost (fun e _ => (c e : ℝ)) (fun e => {e})) := by
  intro h
  rcases h 1 (by norm_num) with
    ⟨V, E, instV, instDV, instE, instDE, ends, c, hloops, hc, hN, hB⟩
  let := instV
  let := instDV
  let := instE
  let := instDE
  have hD := (hN (fun e => {e})).mpr rfl
  have hlt := hB (fun e => {e}) hD.1
  have hnonneg := designCost_nonneg_of_positive c hc (fun e => {e})
  norm_num at hlt
  linarith
