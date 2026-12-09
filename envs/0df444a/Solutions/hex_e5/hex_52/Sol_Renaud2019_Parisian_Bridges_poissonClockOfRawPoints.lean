-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.poissonClockOfRawPoints
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:54:08.105153+00:00
-- url     : https://prove2.me/submissions/6df7038f-ad1e-433d-8554-fcb5c87bf985

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_22.hex_d2.Thm_Renaud2019_Parisian_Bridges_orderedLocallyFiniteTimes
import Theorems.hex_3f.hex_9d.Thm_Renaud2019_Parisian_Bridges_orderedTimesMeasurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 650000

theorem solution {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (p : ℝ) (X : ℕ → Ξ → ℝ≥0) (A : ℕ → Set Ξ) (G : Set Ξ)
    (hX : ∀ i, Measurable (X i)) (hA : ∀ i, MeasurableSet (A i))
    (hG : MeasurableSet G) (hae : ∀ᵐ η ∂Q, η ∈ G)
    (hgood : ∀ η ∈ G, let S := {s | ∃ i, η ∈ A i ∧ X i η = s}
      S ⊆ Ioi 0 ∧ (∀ t, (S ∩ Iic t).Finite) ∧ ∀ t, ∃ s ∈ S, t < s)
    (hvoid : ∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioi 0 → volume B < ⊤ →
      Q {η | ∀ i, η ∈ A i → (X i η : ℝ) ∉ B} =
        ENNReal.ofReal (Real.exp (-p*(volume B).toReal))) :
    ∃ (R : Measure (ℕ → ℝ≥0)) (T : ℕ → (ℕ → ℝ≥0) → ℝ≥0),
      IsPoissonClock R p T := by
  classical
  have hunit : Tendsto (fun n : ℕ => (n : ℝ≥0)+1) atTop atTop := by
    apply tendsto_atTop.2
    intro t
    obtain ⟨j,hj⟩ := exists_nat_ge (t : ℝ)
    have h' : t ≤ (j : ℝ≥0) := by exact_mod_cast hj
    filter_upwards [eventually_ge_atTop j] with n hn
    exact h'.trans ((Nat.cast_le.mpr hn).trans le_self_add)
  let X' (i : ℕ) (η : Ξ) : ℝ≥0 := if η ∈ G then X i η else (i : ℝ≥0)+1
  let A' (i : ℕ) : Set Ξ := (A i ∩ G) ∪ Gᶜ
  let S (η : Ξ) : Set ℝ≥0 := {s | ∃ i, η ∈ A' i ∧ X' i η = s}
  have hX' (i : ℕ) : Measurable (X' i) := (hX i).ite hG measurable_const
  have hA' (i : ℕ) : MeasurableSet (A' i) := ((hA i).inter hG).union hG.compl
  have hen (η : Ξ) : ∃ T : ℕ → ℝ≥0, 0 < T 0 ∧ StrictMono T ∧ Tendsto T atTop atTop ∧
      range T = S η := by
    by_cases h : η ∈ G
    · have he : S η = {s | ∃ i, η ∈ A i ∧ X i η = s} := by
        ext s; simp [S, A', X', h]
      rw [he]
      obtain ⟨hp, hf, hu⟩ := hgood η h
      exact Bridges.orderedLocallyFiniteTimes _ hp hf hu
    · let f (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1
      refine ⟨f, by dsimp [f]; positivity, ?_, ?_, ?_⟩
      · intro a b hab
        dsimp [f]
        exact add_lt_add_left (by exact_mod_cast hab) 1
      · exact hunit
      · ext y
        simp [S, A', X', h, f, mem_range]
  let Tf (n : ℕ) (η : Ξ) := Classical.choose (hen η) n
  have H (η : Ξ) : 0 < Tf 0 η ∧ StrictMono (fun n => Tf n η) ∧
      Tendsto (fun n => Tf n η) atTop atTop ∧ range (fun n => Tf n η) = S η :=
    Classical.choose_spec (hen η)
  have hTf := Bridges.orderedTimesMeasurable X' Tf A' hX' hA'
    (fun η => (H η).2.1) (fun η => (H η).2.2.2)
  let F (η : Ξ) (n : ℕ) := Tf n η
  have hF : Measurable F := measurable_pi_lambda _ hTf
  let R := Q.map F
  letI : IsProbabilityMeasure R := Q.isProbabilityMeasure_map hF.aemeasurable
  -- The target model requires good timestamps on every possible sequence,
  -- not just almost surely. Patch all sequences outside that measurable set.
  let J : Set (ℕ → ℝ≥0) := {w | 0 < w 0 ∧ StrictMono w ∧ Tendsto w atTop atTop}
  have hJ : MeasurableSet J := by
    have eqJ : J = {w | 0 < w 0} ∩
        (⋂ n : ℕ, {w | w n < w (n+1)}) ∩
        (⋂ j : ℕ, ⋃ n : ℕ, {w | (j : ℝ≥0) ≤ w n}) := by
      ext w
      simp only [J, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_iUnion]
      constructor
      · rintro ⟨hp, hm, ht⟩
        exact ⟨⟨hp, fun n => hm (Nat.lt_succ_self n)⟩, fun j =>
          ((tendsto_atTop.1 ht (j : ℝ≥0))).exists⟩
      · rintro ⟨⟨hp, hm⟩, hh⟩
        have hsm := strictMono_nat_of_lt_succ hm
        refine ⟨hp, hsm, tendsto_atTop.2 (fun t => ?_)⟩
        have ⟨j,hj⟩ := exists_nat_ge (t : ℝ)
        obtain ⟨n,hn⟩ := hh j
        have hj' : t ≤ (j : ℝ≥0) := by exact_mod_cast hj
        filter_upwards [eventually_ge_atTop n] with m hm
        exact hj'.trans (hn.trans (hsm.monotone hm))
    rw [eqJ]
    exact ((measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (MeasurableSet.iInter (fun n => measurableSet_lt (measurable_pi_apply n)
        (measurable_pi_apply (n+1))))).inter
      (MeasurableSet.iInter (fun j => MeasurableSet.iUnion (fun n =>
        measurableSet_le measurable_const (measurable_pi_apply n))))
  let T (n : ℕ) (w : ℕ → ℝ≥0) := if w ∈ J then w n else (n : ℝ≥0)+1
  have hT (n : ℕ) : Measurable (T n) := (measurable_pi_apply n).ite hJ measurable_const
  refine ⟨R,T, inferInstance,hT, ?_, ?_⟩
  · intro w
    by_cases h : w ∈ J
    · change 0 < w 0 ∧ StrictMono w ∧ Tendsto w atTop atTop at h
      simpa only [T, if_pos (show w ∈ J from h)] using h
    · simp only [T, if_neg h]
      exact ⟨by positivity, fun a b hab => add_lt_add_left (by exact_mod_cast hab) 1,
        hunit⟩
  · intro B hB hb hfin
    have hEvt : MeasurableSet {w | ∀ n, (T n w : ℝ) ∉ B} := by
      have he : {w | ∀ n, (T n w : ℝ) ∉ B} =
          ⋂ n, ((fun w => (T n w : ℝ)) ⁻¹' B)ᶜ := by ext w; simp
      rw [he]
      exact MeasurableSet.iInter (fun n =>
        ((measurable_coe_nnreal_real.comp (hT n)) hB).compl)
    rw [show R = Q.map F from rfl, Measure.map_apply hF hEvt, ← hvoid B hB hb hfin]
    apply measure_congr
    filter_upwards [hae] with η hη
    have hfJ : F η ∈ J := ⟨(H η).1,(H η).2.1,(H η).2.2.1⟩
    apply propext
    change (∀ n, (T n (F η) : ℝ) ∉ B) ↔ ∀ i, η ∈ A i → (X i η : ℝ) ∉ B
    simp only [T, if_pos hfJ, F]
    constructor
    · intro hh i hi
      have hm : X i η ∈ range (fun n => Tf n η) := by
        rw [(H η).2.2.2]
        exact ⟨i, by simp [A', hη, hi], by simp [X', hη]⟩
      obtain ⟨n,hn⟩ := hm
      rw [← hn]
      exact hh n
    · intro hh n
      have hm : Tf n η ∈ S η := by rw [← (H η).2.2.2]; exact mem_range_self _
      obtain ⟨i,hi,he⟩ := hm
      rw [← he]
      have hAi : η ∈ A i := by simpa [A', hη] using hi
      simpa [X', hη] using hh i hAi
