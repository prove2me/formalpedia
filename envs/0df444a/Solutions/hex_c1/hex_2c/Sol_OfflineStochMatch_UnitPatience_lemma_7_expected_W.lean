-- Prove2me | solution 1 for OfflineStochMatch.UnitPatience.lemma_7_expected_W
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T14:39:58.331656+00:00
-- url     : https://prove2.me/submissions/8cf542d7-a95e-42c2-8265-c04d4027df9c

import Mathlib
import Definitions.hex_2d.hex_b3.Def_OfflineStochMatch_UnitPatience_Setting

/-
Brubach, Grammel, Ma, MacRury and Srinivasan, arXiv:2106.06892v3,
proof of Lemma 7, first display on p. 17.
Prove2Me statement and imported setting by mikedeng1.
Related first-hit argument in Nickrobbins95's submission
1fbe504f-e5fc-452c-964b-35f2458ee2e4 for the earlier Theorem 2.
Direct prefix expansion by Shannon (OpenAI Codex, GPT-6) with Codex
subagents under Alexander Richard Towell's direction.
-/

open Finset OfflineStochMatch.UnitPatience

namespace FirstRoundedActive

variable {E : Type} [DecidableEq E] (w : E → ℝ) (Y : Finset E) (P : E → Bool)

noncomputable def score (L : List E) : ℝ :=
  ∑ i : Fin L.length, w (L.get i) * YP Y P (L.get i) *
    ∏ j ∈ univ.filter (fun j : Fin L.length => j < i), (1 - YP Y P (L.get j))

lemma cons_score (a : E) (L : List E) :
    score w Y P (a :: L) =
      w a * YP Y P a + (1 - YP Y P a) * score w Y P L := by
  unfold score
  change (∑ i : Fin (L.length+1), w ((a :: L).get i) * YP Y P ((a :: L).get i) *
    ∏ j ∈ univ.filter (fun j : Fin (L.length+1) => j < i), (1 - YP Y P ((a :: L).get j))) = _
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.prod_filter, Fin.prod_univ_succ, Finset.prod_filter]
    simp [Fin.succ_lt_succ_iff, mul_left_comm]

lemma pointwise (L : List E) :
    (match (L.filter (fun e => decide (e ∈ Y))).find? P with
    | some e => w e
    | none => 0) = score w Y P L := by
  induction L with
  | nil => simp [score]
  | cons a L ih =>
    rw [cons_score, ← ih]
    by_cases h : a ∈ Y <;> cases e : P a <;>
      simp [h, e, YP]

end FirstRoundedActive

theorem solution {V₁ V₂ E : Type} [Fintype E] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq E]
    (G : BipGraph V₁ V₂ E) (w p y : E → ℝ) (t : V₂ → ℕ∞)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (hy : LPFeasible G p y t)
    (μ : Finset E → ℝ) (hμ : IsRounding G y t μ)
    (ord : V₂ → List E) (hord : IsWeightOrder G w ord) (v : V₂) :
    EW w p ord v μ =
      ∑ Y, μ Y * ∑ P : E → Bool, OfflineStochMatch.InfinitePatience.coinWeight p P *
        ∑ i : Fin (ord v).length, w ((ord v).get i) * YP Y P ((ord v).get i) *
          ∏ j ∈ univ.filter (fun j : Fin (ord v).length => j < i), (1 - YP Y P ((ord v).get j)) := by
  unfold EW
  refine Finset.sum_congr rfl fun Y _ => congrArg (μ Y * ·) ?_
  refine Finset.sum_congr rfl fun P _ =>
    congrArg (OfflineStochMatch.InfinitePatience.coinWeight p P * ·) ?_
  exact FirstRoundedActive.pointwise w Y P (ord v)
