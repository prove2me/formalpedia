-- Prove2me | solution 1 for FoundationsRL.LSVI.elliptic_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:48:24.729991+00:00
-- url     : https://prove2.me/submissions/ba42fafd-32ae-4622-9af8-78b47699e6b0

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux
import Theorems.hex_90.hex_0f.Thm_BanditAlgorithm_elliptical_potential_lemma

open MeasureTheory ProbabilityTheory FoundationsRL.LSVI
open scoped Matrix

lemma EA_min_le (b q : ℝ) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    min 1 (b * Real.sqrt q) ≤ (1 + b) * Real.sqrt (min 1 q) := by
  rcases le_total q 1 with h | h
  · rw [min_eq_right h]
    have := Real.sqrt_nonneg q
    calc min 1 (b * Real.sqrt q) ≤ b * Real.sqrt q := min_le_right _ _
      _ ≤ (1 + b) * Real.sqrt q := by nlinarith
  · rw [min_eq_left h, Real.sqrt_one]
    calc min 1 (b * Real.sqrt q) ≤ 1 := min_le_left _ _
      _ ≤ (1 + b) * 1 := by linarith

lemma EA_dot_self {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [dotProduct, sq]

lemma EA_Icc_range (T : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 T, f t = ∑ t ∈ Finset.range T, f (t + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (f := f) (a := 0) (b := T) (c := 1)]
  rfl

lemma EA_Ico_range {d : ℕ} (t : ℕ) (f : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    ∑ i ∈ Finset.Ico 1 (t + 1), f i = ∑ s ∈ Finset.range t, f (s + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (f := f) (a := 0) (b := t) (c := 1)]

lemma EA_gram_pd {S A : Type*} {d : ℕ} (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (s : ℕ → ℕ → S) (a : ℕ → ℕ → A) (t h : ℕ) : (gram ϕ s a t h).PosDef := by
  unfold gram
  rw [add_comm]
  refine Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum _ fun τ _ => ?_)
  have hh := Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp (ϕ (s τ h) (a τ h)))
  rwa [star_trivial] at hh

theorem solution {S A : Type*} {d : ℕ} (hd : 1 ≤ d) (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (hϕ : ∀ x b, ‖ϕ x b‖ ≤ 1) (s : ℕ → ℕ → S) (a : ℕ → ℕ → A) (h T : ℕ) (b : ℝ)
    (hb : 0 ≤ b) :
    ∑ t ∈ Finset.Icc 1 T, min 1 (b * ellNorm (gram ϕ s a t h) (ϕ (s t h) (a t h))) ≤
      (1 + b) * Real.sqrt (2 * d * T * Real.log (1 + (T : ℝ) / d)) := by
  set x : ℕ → Fin d → ℝ := fun k => WithLp.ofLp (ϕ (s k h) (a k h)) with hx
  have ha : ∀ t ∈ Finset.range T, Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1)) ≤ 1 := by
    intro t _
    rw [hx]; dsimp only
    rw [EA_dot_self, Real.sqrt_sq (norm_nonneg _)]
    exact hϕ _ _
  have hpot := BanditAlgorithm.elliptical_potential_lemma (by omega : 0 < d)
    (V₀ := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosDef.one (L := 1) x (n := T) ha
  have hgram : ∀ t, gram ϕ s a (t + 1) h =
      1 + ∑ s' ∈ Finset.range t, Matrix.vecMulVec (x (s' + 1)) (x (s' + 1)) := by
    intro t
    unfold gram
    rw [add_comm, EA_Ico_range]
  set m : ℕ → ℝ := fun t => min 1 (x t ⬝ᵥ (gram ϕ s a t h)⁻¹ *ᵥ x t) with hm
  have hm0 : ∀ t, 0 ≤ m t := by
    intro t
    have hpd := EA_gram_pd ϕ s a t h
    have := hpd.inv.posSemidef.dotProduct_mulVec_nonneg (x t)
    rw [star_trivial] at this
    exact le_min zero_le_one this
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum : ∑ t ∈ Finset.Icc 1 T, m t ≤ 2 * d * Real.log (1 + (T : ℝ) / d) := by
    rw [EA_Icc_range]
    have e : ∑ t ∈ Finset.range T, m (t + 1) = ∑ t ∈ Finset.range T,
        min 1 (x (t + 1) ⬝ᵥ (1 + ∑ s' ∈ Finset.range t,
          Matrix.vecMulVec (x (s' + 1)) (x (s' + 1)))⁻¹ *ᵥ x (t + 1)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hm]; dsimp only; rw [hgram]
    rw [e]
    refine hpot.1.trans (hpot.2.trans (le_of_eq ?_))
    rw [Matrix.trace_one, Matrix.det_one, Real.one_rpow, Fintype.card_fin]
    congr 2
    field_simp
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      min 1 (b * ellNorm (gram ϕ s a t h) (ϕ (s t h) (a t h))) ≤ (1 + b) * Real.sqrt (m t) := by
    intro t _
    have hq : 0 ≤ x t ⬝ᵥ (gram ϕ s a t h)⁻¹ *ᵥ x t := by
      have hpd := EA_gram_pd ϕ s a t h
      have := hpd.inv.posSemidef.dotProduct_mulVec_nonneg (x t)
      rwa [star_trivial] at this
    exact EA_min_le b _ hb hq
  have hCS : ∑ t ∈ Finset.Icc 1 T, Real.sqrt (m t) ≤
      Real.sqrt (T * ∑ t ∈ Finset.Icc 1 T, m t) := by
    apply Real.le_sqrt_of_sq_le
    have := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 T) (f := fun t => Real.sqrt (m t))
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun t _ => Real.sq_sqrt (hm0 t)
  calc ∑ t ∈ Finset.Icc 1 T, min 1 (b * ellNorm (gram ϕ s a t h) (ϕ (s t h) (a t h)))
      ≤ ∑ t ∈ Finset.Icc 1 T, (1 + b) * Real.sqrt (m t) := Finset.sum_le_sum hterm
    _ = (1 + b) * ∑ t ∈ Finset.Icc 1 T, Real.sqrt (m t) := by rw [Finset.mul_sum]
    _ ≤ (1 + b) * Real.sqrt (T * ∑ t ∈ Finset.Icc 1 T, m t) :=
        mul_le_mul_of_nonneg_left hCS (by linarith)
    _ ≤ (1 + b) * Real.sqrt (2 * d * T * Real.log (1 + (T : ℝ) / d)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply Real.sqrt_le_sqrt
        have hT0 : (0 : ℝ) ≤ T := by positivity
        have := mul_le_mul_of_nonneg_left hsum hT0
        linarith
