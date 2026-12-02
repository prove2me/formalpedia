-- Prove2me | solution 1 for KurtzProtter91.Integrals.stepApprox_dist_le
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-01T23:15:39.582057+00:00
-- url     : https://prove2.me/submissions/946361ef-aefa-453b-b2a6-3fbad16d0ca2

import Mathlib
import Definitions.hex_bf.hex_86.Def_KurtzProtter91_Integrals_Skorohod
import Definitions.hex_ce.hex_0e.Def_KurtzProtter91_Integrals_StepApprox

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

open KurtzProtter91 KurtzProtter91.Integrals

/-- A cadlag path is right-continuous: `ContinuousWithinAt z (Ici t) t` at every `t`. -/
private theorem cadlag_rc {E : Type*} [MetricSpace E] (z : ℝ≥0 → E) (hz : IsCadlag z) (t : ℝ≥0) :
    ContinuousWithinAt z (Set.Ici t) t :=
  hz.1 t

namespace P2MHole01_700adb8b
universe u_1
theorem solution {E : Type u_1} [inst : MetricSpace E] (f : ℝ≥0 → E) (a t : ℝ≥0)
  (hrc : ContinuousWithinAt f (Set.Ici t) t) :
  ContinuousWithinAt (fun (s : ℝ≥0) => dist (f s) (f a)) (Set.Ici t) t := by
  fun_prop
end P2MHole01_700adb8b

/-- If `f` is right-continuous at `t`, so is `s ↦ dist (f s) (f a)`. -/
private theorem rc_dist {E : Type*} [MetricSpace E] (f : ℝ≥0 → E) (a t : ℝ≥0)
    (hrc : ContinuousWithinAt f (Set.Ici t) t) :
    ContinuousWithinAt (fun s : ℝ≥0 => dist (f s) (f a)) (Set.Ici t) t := by
  (first | exact P2MHole01_700adb8b.solution f a t hrc | (apply P2MHole01_700adb8b.solution <;> assumption))

/-- The first-passage set of `z` after `τ` past threshold `a` (as in the definition of
`stepTimes ε θ z (k+1)` with `τ = stepTimes ε θ z k` and `a = ε·θ k`). -/
private def Sset {E : Type*} [MetricSpace E] (z : ℝ≥0 → E) (τ : ℝ≥0∞) (a : ℝ) : Set ℝ≥0 :=
  {s : ℝ≥0 | τ < (s : ℝ≥0∞) ∧
    a ≤ max (dist (z s) (z τ.toNNReal)) (dist (leftLim z s) (z τ.toNNReal))}

-- riskiest
/-- On `[τ, τ_{k+1})` the path stays within `a` of `z τ`: if `s ↦ dist (z s) (z τ)` is
right-continuous at `t` and `t < inf Sset z τ a`, then `dist (z t) (z τ) ≤ a`. -/
private theorem stepMain {E : Type*} [MetricSpace E] (z : ℝ≥0 → E) (τ : ℝ≥0∞) (t : ℝ≥0) (a : ℝ)
    (ha : 0 < a) (htau : τ ≤ t)
    (hrc : ContinuousWithinAt (fun s : ℝ≥0 => dist (z s) (z τ.toNNReal)) (Set.Ici t) t)
    (ht : t < sInf ((fun s : ℝ≥0 => (s : ℝ≥0∞)) '' Sset z τ a)) :
    dist (z t) (z τ.toNNReal) ≤ a := by
  by_contra h
  have hgt : a < dist (z t) (z τ.toNNReal) := by simpa using not_le.mp h
  -- first, τ < t: if τ = t then z τ.toNNReal = z t, contradicting `hgt`
  have htau_lt : τ < (t : ℝ≥0∞) := by
    by_contra heq
    have h2 : (t : ℝ≥0∞) ≤ τ := by
      by_contra h2n
      exact heq (not_le.mp h2n)
    have heq' : τ = (t : ℝ≥0∞) := le_antisymm htau h2
    have ht0 : τ.toNNReal = t := by simpa [heq']
    have hd0 : dist (z t) (z τ.toNNReal) = 0 := by simpa [ht0]
    linarith [hd0]
  -- so `t` itself witnesses `Sset z τ a`
  have htS : t ∈ Sset z τ a :=
    ⟨htau_lt, le_trans (le_of_lt hgt) (le_max_left (dist (z t) (z τ.toNNReal)) (dist (leftLim z t) (z τ.toNNReal)))⟩
  have hmem : (t : ℝ≥0∞) ∈ (fun s : ℝ≥0 => (s : ℝ≥0∞)) '' Sset z τ a := ⟨t, htS, rfl⟩
  have hinf : sInf ((fun s : ℝ≥0 => (s : ℝ≥0∞)) '' Sset z τ a) ≤ (t : ℝ≥0∞) := sInf_le hmem
  exact lt_irrefl _ (lt_of_lt_of_le ht hinf)

theorem solution {E : Type*} [MetricSpace E] (ε : ℝ) (hε : 0 < ε) (θ : ℕ → ℝ)
    (hθ : ∀ k, θ k ∈ Set.Icc (1 / 2 : ℝ) 1) (z : ℝ≥0 → E) (hz : IsCadlag z) (t : ℝ≥0) :
    dist (z t) (stepApprox ε θ z t) ≤ ε := by
  unfold stepApprox
  split_ifs with h
  · -- if: k = Nat.find h, with τ_k ≤ t < τ_{k+1}
    set k := Nat.find h with hk
    have hτk : stepTimes ε θ z k ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < stepTimes ε θ z (k + 1) := by
      simpa [hk] using Nat.find_spec h
    set τ : ℝ≥0∞ := stepTimes ε θ z k with hτ
    set a : ℝ := ε * θ k with ha
    have hθk : θ k ∈ Set.Icc (1 / 2 : ℝ) 1 := hθ k
    have ha_le : a ≤ ε := by simpa [ha] using mul_le_mul_of_nonneg_left hθk.2 (le_of_lt hε)
    have ha_pos : 0 < a := by
      have : 0 < θ k := by linarith [hθk.1]
      simpa [ha] using mul_pos hε this
    have hz_rc : ContinuousWithinAt z (Set.Ici t) t := cadlag_rc z hz t
    have hrc : ContinuousWithinAt (fun s : ℝ≥0 => dist (z s) (z τ.toNNReal)) (Set.Ici t) t :=
      rc_dist z (τ.toNNReal) t hz_rc
    have htau : τ ≤ t := by simpa [hτ] using hτk.1
    -- `stepTimes ε θ z (k + 1)` is exactly `sInf (image (Sset z τ a))` (by `τ`, `a`)
    have hstep : t < sInf ((fun s : ℝ≥0 => (s : ℝ≥0∞)) '' Sset z τ a) := by
      simpa [stepTimes, Sset] using hτk.2
    have hmain : dist (z t) (z τ.toNNReal) ≤ a := stepMain z τ t a ha_pos htau hrc hstep
    have hgoal : dist (z t) (z τ.toNNReal) ≤ ε := le_trans hmain ha_le
    simpa [hτ, hk] using hgoal
  · -- else: no such k, so stepApprox = z t
    rw [dist_self]
    exact le_of_lt hε
