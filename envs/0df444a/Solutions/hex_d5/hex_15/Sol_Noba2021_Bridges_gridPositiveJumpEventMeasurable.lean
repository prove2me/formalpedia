-- Prove2me | solution 1 for Noba2021.Bridges.gridPositiveJumpEventMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:41:33.196586+00:00
-- url     : https://prove2.me/submissions/b3dc5766-5dc4-46f6-82aa-a1c3e2230853

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (hX : Adapted F X) (T : ℝ≥0) :
    let δ (n : ℕ) := (T:ℝ)/((n:ℝ)+1)
    let e (n i : ℕ) := Real.toNNReal ((i:ℝ)*δ n)
    MeasurableSet[F T] {ω | ∃ m : ℕ, ∃ᶠ n : ℕ in atTop, ∃ i < n+1,
        1/((m:ℝ)+1)<X (e n (i+1)) ω-X (e n i) ω} := by
  dsimp only
  let δ (n : ℕ) := (T:ℝ)/((n:ℝ)+1)
  let e (n i : ℕ) := Real.toNNReal ((i:ℝ)*δ n)
  have he (n i : ℕ) (hi : i≤n+1) : e n i≤T := by
    have H : ((n:ℝ)+1)*δ n=T := by
      unfold δ
      field_simp [show (n:ℝ)+1≠0 by positivity]
    have hn : (i:ℝ)≤(n:ℝ)+1 := by exact_mod_cast hi
    have hd : 0≤δ n := by unfold δ; positivity
    have ha := mul_le_mul_of_nonneg_right hn hd
    rw [H] at ha
    exact (Real.toNNReal_mono ha).trans_eq (show Real.toNNReal (T:ℝ)=T from Real.toNNReal_coe)
  let A (m n i : ℕ) := {ω | 1/((m:ℝ)+1)<X (e n (i+1)) ω-X (e n i) ω}
  have hA (m n i : ℕ) (hi : i<n+1) : MeasurableSet[F T] (A m n i) := by
    have h1 := (hX (e n (i+1))).mono (F.mono (he n (i+1) hi)) le_rfl
    have h2 := (hX (e n i)).mono (F.mono (he n i hi.le)) le_rfl
    exact measurableSet_lt measurable_const (h1.sub h2)
  let B (m n : ℕ) := ⋃ i : Fin (n+1), A m n i
  have hB (m n : ℕ) : MeasurableSet[F T] (B m n) :=
    MeasurableSet.iUnion (fun i : Fin (n+1) => hA m n i i.2)
  let C := ⋃ m : ℕ, ⋂ N : ℕ, ⋃ n : ℕ, ⋃ _ : N≤n, B m n
  have hC : MeasurableSet[F T] C := MeasurableSet.iUnion fun m => MeasurableSet.iInter fun N =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ : N≤n => hB m n
  have hEq : C = {ω | ∃ m : ℕ, ∃ᶠ n : ℕ in atTop, ∃ i < n+1,
        1/((m:ℝ)+1)<X (e n (i+1)) ω-X (e n i) ω} := by
    ext ω
    simp only [C,B,A,mem_iUnion,mem_iInter,mem_setOf_eq,frequently_atTop]
    constructor
    · rintro ⟨m,h⟩
      exact ⟨m,fun N => by
        obtain ⟨n,hn,i,hi⟩ := h N
        exact ⟨n,hn,i,i.2,hi⟩⟩
    · rintro ⟨m,h⟩
      exact ⟨m,fun N => by
        obtain ⟨n,hn,i,hi,hA'⟩ := h N
        exact ⟨n,hn,⟨i,hi⟩,hA'⟩⟩
  exact hEq ▸ hC
