-- Prove2me | solution 1 for ARTreeCover.Supplement.theorem_42
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:41:43.189889+00:00
-- url     : https://prove2.me/submissions/28b5b798-e217-4769-a4e6-cbe6b0524b52

import Mathlib
import Definitions.hex_fa.hex_64.Def_ARTreeCover_WGraph
import Definitions.hex_e0.hex_2c.Def_ARTreeCover_logL
import Definitions.hex_7e.hex_af.Def_ARTreeCover_Supplement_DoublingDimLE
import Definitions.hex_4d.hex_14.Def_ARTreeCover_Supplement_HighwayDimLE
import Definitions.hex_a3.hex_41.Def_ARTreeCover_Supplement_IsAlmostRamseyEmbedding

open scoped ENNReal
open ARTreeCover ARTreeCover.Supplement

open MeasureTheory Metric

private theorem pack {V E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Finset V) (Δ : ℝ) (hΔ : 0 < Δ)
    (hcard : (s.card : ℝ) ≤ 2 ^ Module.finrank ℝ E) :
    ∃ f : V → E, (∀ u ∈ s, f u ∈ Metric.ball (0 : E) (2 * Δ)) ∧
      ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Δ ≤ dist (f u) (f v) := by
  classical
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one] at hcard
    have hlt : (s.card : ℝ) < 2 ^ Module.finrank ℝ E := by linarith
    obtain ⟨f, hf, hd⟩ := ih hlt.le
    have hvol : μ (⋃ i ∈ s, Metric.ball (f i) Δ) < μ (Metric.ball (0 : E) (2 * Δ)) := by
      refine (measure_biUnion_finset_le s (fun i => Metric.ball (f i) Δ)).trans_lt ?_
      simp_rw [μ.addHaar_ball_of_pos _ hΔ, μ.addHaar_ball_of_pos _ (show 0 < 2 * Δ by positivity)]
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), mul_pow]
      exact ENNReal.mul_lt_mul_left (measure_ball_pos μ 0 one_pos).ne' measure_ball_ne_top
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (mul_lt_mul_of_pos_right hlt (by positivity)))
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp (mt measure_mono (not_le.mpr hvol))
    have hfar : ∀ i ∈ s, Δ ≤ dist x (f i) := by
      intro i hi
      exact le_of_not_gt fun h => hn (Set.mem_biUnion hi (Metric.mem_ball.mpr h))
    refine ⟨Function.update f a x, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | h
      · simpa using hx
      · simpa [Function.update_of_ne (show i ≠ a from fun e => ha (e ▸ h))] using hf i h
    · intro i hi j hj hij
      by_cases ei : i = a
      · subst i
        have hj' := (Finset.mem_insert.mp hj).resolve_left (Ne.symm hij)
        simpa [Function.update_of_ne (Ne.symm hij)] using hfar j hj'
      have hi' := (Finset.mem_insert.mp hi).resolve_left ei
      by_cases ej : j = a
      · subst j
        simpa [Function.update_of_ne ei, dist_comm] using hfar i hi'
      simpa [Function.update_of_ne ei, Function.update_of_ne ej] using
        hd i hi' j ((Finset.mem_insert.mp hj).resolve_left ej) hij

private theorem embed {V : Type} [Fintype V] [Nonempty V] (G : WGraph V) {Δ s α : ℝ}
    (hΔ : 0 < Δ) (hs : s ≤ Fintype.card V) (hα : 4 ≤ α)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ∃ D : ℕ, (D : ℝ) ≤ 4 * logL (Fintype.card V) ∧
      ∃ f : V → PiLp q (fun _ : Fin D => ℝ), IsAlmostRamseyEmbedding G f Δ s α := by
  let D := ⌈logL (Fintype.card V)⌉₊
  have hl : 1 ≤ logL (Fintype.card V) := le_max_left _ _
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  refine ⟨D, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show 0 ≤ logL (Fintype.card V) by linarith)
    unfold D
    linarith
  let E := PiLp q (fun _ : Fin D => ℝ)
  have hdim : Module.finrank ℝ E = D := by
    rw [(WithLp.linearEquiv q ℝ (Fin D → ℝ)).finrank_eq]
    simp
  obtain ⟨f, hf, hd⟩ := pack (E := E) (Finset.univ : Finset V) Δ hΔ (by
    rw [hdim, Finset.card_univ, ← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hn).mp
      ((le_max_right _ _).trans (Nat.le_ceil _)))
  refine ⟨f, Finset.univ, by simpa using hs, ?_⟩
  intro u hu v huv
  constructor
  · by_cases he : u = v
    · subst v
      exact iInf_le_of_le SimpleGraph.Walk.nil (by simp [WGraph.walkWeight])
    exact huv.trans (ENNReal.ofReal_le_ofReal (hd u hu v (Finset.mem_univ _) he))
  · have h₁ := Metric.mem_ball.mp (hf u hu)
    have h₂ := Metric.mem_ball.mp (hf v (Finset.mem_univ _))
    rw [dist_comm (f v)] at h₂
    exact (dist_triangle _ (0 : E) _).trans (by nlinarith)

private def Admissible (d : ℝ) := d = 0 ∨ 1 ≤ d

private theorem denMul {a b : ℝ} (ha : Admissible a) (hb : Admissible b) : Admissible (a * b) := by
  rcases ha with rfl | ha
  · exact Or.inl (zero_mul _)
  rcases hb with rfl | hb
  · exact Or.inl (mul_zero _)
  exact Or.inr (one_le_mul_of_one_le_of_one_le ha hb)

private theorem denLog (x : ℝ) : Admissible (logL x) := Or.inr (le_max_left _ _)

private theorem denFour : Admissible 4 := Or.inr (by norm_num)

private theorem denDiv {x d : ℝ} (h : Admissible d) (hx : 0 ≤ x) : x / d ≤ x := by
  rcases h with rfl | h
  · simpa using hx
  exact div_le_self hx h

private theorem denPow {x : ℝ} (n : ℕ) (h : Admissible x) : Admissible (x ^ n) := by
  rcases h with rfl | h
  · cases n <;> simp [Admissible]
  exact Or.inr (one_le_pow₀ h)

private theorem denRoot {x p : ℝ} (h : Admissible x) (hp : 0 < p) : Admissible (x ^ p) := by
  rcases h with rfl | h
  · exact Or.inl (Real.zero_rpow hp.ne')
  exact Or.inr (Real.one_le_rpow h hp.le)

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] (G : WGraph V) (k : ℕ) (Δ ε : ℝ),
        1 ≤ k → 0 < Δ → 0 < ε → G.graph.Connected →
        (∀ d : ℝ, DoublingDimLE G d →
          (∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], ∃ D : ℕ, (D : ℝ) ≤ C * logL (Fintype.card V) ∧
              ∃ f : V → PiLp q (fun _ : Fin D => ℝ), IsAlmostRamseyEmbedding G f Δ ((Fintype.card V : ℝ) / (C * logL (Fintype.card V)) * (max 1 d) ^ (-((1 : ℝ) / k))) (C * k))) ∧
        (∀ h : ℕ, HighwayDimLE G ε h →
          (ε ≤ 1 →
            (∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], ∃ D : ℕ, (D : ℝ) ≤ C * logL (Fintype.card V) ∧
                ∃ f : V → PiLp q (fun _ : Fin D => ℝ), IsAlmostRamseyEmbedding G f Δ ((Fintype.card V : ℝ) / (C * (max 1 (h : ℝ)) ^ 2)) (C / ε))) ∧
          (∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], ∃ D : ℕ, (D : ℝ) ≤ C * logL (Fintype.card V) ∧
              ∃ f : V → PiLp q (fun _ : Fin D => ℝ), IsAlmostRamseyEmbedding G f Δ ((Fintype.card V : ℝ) / (C * logL (Fintype.card V)) * (max 1 (h : ℝ)) ^ (-((1 : ℝ) / k))) (C * k))) := by
  refine ⟨4, by norm_num, ?_⟩
  intro V _ G k Δ ε hk hΔ hε hc
  let _ := hc.nonempty
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hα : (4 : ℝ) ≤ 4 * k := by linarith
  have hcount : ∀ x : ℝ, (Fintype.card V : ℝ) / (4 * logL (Fintype.card V)) *
      (max 1 x) ^ (-((1 : ℝ) / k)) ≤ Fintype.card V := by
    intro x
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_div]
    exact denDiv (denMul (denMul denFour (denLog _))
      (denRoot (Or.inr (le_max_left _ _)) (by positivity))) (by positivity)
  refine ⟨fun d _ => embed G hΔ (hcount d) hα, fun h _ => ⟨?_, embed G hΔ (hcount h) hα⟩⟩
  intro hε'
  exact embed G hΔ (denDiv (denMul denFour (denPow 2 (Or.inr (le_max_left _ _)))) (by positivity))
    ((le_div_iff₀ hε).mpr (by linarith))
