-- Prove2me | solution 1 for Noba2018.Periodic.finite_arrival_mesh_correction_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:36:20.811854+00:00
-- url     : https://prove2.me/submissions/fc70c6d6-19a8-4bdf-83a3-aadfb89bf9b9

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_ba.hex_e1.Def_Noba2018_Periodic_rightMeshIndex
import Theorems.hex_43.hex_38.Thm_Noba2018_Periodic_right_closed_cell_endpoints_tendsto

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem finite_strictly_increasing_row_separated (T : ℕ → ℝ≥0) (hT : StrictMono T) (n : ℕ) :
    ∃ d : ℝ≥0, 0 < d ∧ ∀ i j, i < j → j ≤ n → d ≤ T j-T i := by
  have H (N : ℕ) : ∃ d : ℝ≥0, 0 < d ∧ ∀ i < N, d ≤ T (i+1)-T i := by
    induction N with
    | zero => exact ⟨1,zero_lt_one,fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ N ih =>
      obtain ⟨d,hd,h⟩ := ih
      have hp : 0 < T (N+1)-T N := tsub_pos_of_lt (hT (Nat.lt_succ_self N))
      refine ⟨min d (T (N+1)-T N),lt_min hd hp,?_⟩
      intro i hi
      by_cases he : i = N
      · subst i
        exact min_le_right _ _
      · exact (min_le_left _ _).trans (h i (by omega))
  obtain ⟨d,hd,h⟩ := H n
  exact ⟨d,hd,fun i j hij hj => (h i (hij.trans_le hj)).trans
    (tsub_le_tsub_right (hT.monotone (Nat.succ_le_of_lt hij)) _)⟩

private theorem right_closed_mesh_sum_reindex
    (u : ℕ → ℝ≥0) (hu : StrictMono u) (k N : ℕ)
    (T : ℕ → ℝ≥0) (c : ℕ → ℕ) (J : ℕ → ℝ)
    (hActive : ∀ j, T j ≤ u k ↔ j < N)
    (hCell : ∀ j < N, c j < k ∧ u (c j) < T j ∧ T j ≤ u (c j+1))
    (hInj : ∀ i < N, ∀ j < N, c i = c j → i = j)
    (hZero : ∀ i, (¬∃ j, u i < T j ∧ T j ≤ u (i+1)) → J i = 0) :
    (∑ i ∈ Finset.range k, J i) = ∑ j ∈ Finset.range N, J (c j) := by
  let A := (Finset.range N).image c
  have hsub : A ⊆ Finset.range k := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (hCell j (Finset.mem_range.1 hj)).1
  have H (i : ℕ) (hi : i ∈ Finset.range k) (hin : i ∉ A) : J i = 0 := by
    apply hZero
    rintro ⟨j,hjL,hjU⟩
    have hj : j < N := (hActive j).1
      (hjU.trans (hu.monotone (Nat.succ_le_of_lt (Finset.mem_range.1 hi))))
    obtain ⟨hc,hcL,hcU⟩ := hCell j hj
    have he : c j = i := by
      rcases lt_trichotomy (c j) i with h|h|h
      · exact False.elim (not_lt_of_ge (hcU.trans (hu.monotone (Nat.succ_le_of_lt h))) hjL)
      · exact h
      · exact False.elim (not_lt_of_ge (hjU.trans (hu.monotone (Nat.succ_le_of_lt h))) hcL)
    exact hin (Finset.mem_image.2 ⟨j,Finset.mem_range.2 hj,he⟩)
  calc
    _ = ∑ i ∈ A, J i := (Finset.sum_subset hsub H).symm
    _ = _ := Finset.sum_image (fun i hi j hj hij =>
      hInj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hij)

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    (T : ℕ → ℝ≥0) (hpos : ∀ j, 0 < T j) (hT : StrictMono T) (θ : ℝ≥0)
    (N : ℕ) (hN : ∀ j, T j ≤ θ ↔ j < N)
    (u : ℕ → ℕ → ℝ≥0) (K : ℕ → ℕ) (hCover : ∀ m, θ ≤ u m (K m))
    (hu : ∀ m, StrictMono (u m)) (hu0 : ∀ m, u m 0 = 0)
    (Δ : ℕ → ℝ≥0) (hΔ : Tendsto Δ atTop (𝓝 0)) (hWidth : ∀ m i, u m (i+1) ≤ u m i+Δ m)
    (J : ℕ → ℕ → ℝ) (Z : ℕ → ℝ)
    (hZero : ∀ m i, (¬∃ j, u m i < T j ∧ T j ≤ u m (i+1)) → J m i = 0)
    (hIndividual : ∀ j < N, ∀ c : ℕ → ℕ,
      Tendsto (fun m => u m (c m)) atTop (𝓝[<] (T j)) →
      Tendsto (fun m => u m (c m+1)) atTop (𝓝[Ici (T j)] (T j)) →
      Tendsto (fun m => J m (c m)) atTop (𝓝 (Z j))) :
    Tendsto (fun m => ∑ i ∈ Finset.range
      (rightMeshIndex (u m) θ ⟨K m,hCover m⟩), J m i) atTop
      (𝓝 (∑ j ∈ Finset.range N, Z j)) := by
  let k := fun m => rightMeshIndex (u m) θ ⟨K m,hCover m⟩
  have hk (m : ℕ) : θ ≤ u m (k m) := rightMeshIndex_spec _ _ _
  let c := fun m j => if hj : j<N then
    rightMeshIndex (u m) (T j) ⟨K m,((hN j).2 hj).trans (hCover m)⟩ - 1
    else 0
  have hcell (m j : ℕ) (hj : j<N) : u m (c m j)<T j ∧ T j≤u m (c m j+1) := by
    have H := rightMeshIndex_epoch_cell (u m) (hu m) (hu0 m) (T j) (hpos j)
      ⟨K m,((hN j).2 hj).trans (hCover m)⟩
    exact ⟨by simpa only [c,dif_pos hj] using H.1,
      by simpa only [c,dif_pos hj] using H.2.1⟩
  have hck (m j : ℕ) (hj : j<N) : c m j < k m := by
    by_contra! h
    exact (not_lt_of_ge (((hN j).2 hj).trans ((hk m).trans ((hu m).monotone h))))
      (hcell m j hj).1
  have hNext : θ<T N := lt_of_not_ge (fun h => (Nat.lt_irrefl N) ((hN N).1 h))
  have hGap : 0 < T N-θ := tsub_pos_of_lt hNext
  obtain ⟨d,hd,hSep⟩ := finite_strictly_increasing_row_separated T hT N
  have hEventually : ∀ᶠ m in atTop,
      (∑ i ∈ Finset.range (k m), J m i) = ∑ j ∈ Finset.range N, J m (c m j) := by
    filter_upwards [hΔ.eventually (Iio_mem_nhds hGap),hΔ.eventually (Iio_mem_nhds hd)] with m hGapm hdm
    have huNext : u m (k m) < T N := by
      have h := rightMeshIndex_overshoot (u m) θ (Δ m) ⟨K m,hCover m⟩
        (hu0 m) (hWidth m)
      exact h.trans_lt (by
        calc
          θ+Δ m < θ+(T N-θ) := add_lt_add_right hGapm _
          _ = T N := by rw [add_comm,tsub_add_cancel_of_le hNext.le])
    have hActive (j : ℕ) : T j≤u m (k m) ↔ j<N := by
      constructor
      · intro hj
        by_contra! h
        exact (not_le_of_gt huNext) ((hT.monotone h).trans hj)
      · intro hj
        exact ((hN j).2 hj).trans (hk m)
    have hInj' (i j : ℕ) (hij : i<j) (hj : j<N) : c m i ≠ c m j := by
      intro h
      have hi := hcell m i (hij.trans hj)
      have hj' := hcell m j hj
      rw [← h] at hj'
      have hstep : u m (c m i+1)-u m (c m i) ≤ Δ m :=
        tsub_le_iff_right.2 (by simpa only [add_comm] using hWidth m (c m i))
      exact (not_le_of_gt hdm) ((hSep i j hij hj.le).trans
        ((tsub_le_tsub hj'.2 hi.1.le).trans hstep))
    apply right_closed_mesh_sum_reindex (u m) (hu m) (k m) N T (c m) (J m) hActive
      (fun j hj => ⟨hck m j hj,hcell m j hj⟩) ?_ (hZero m)
    intro i hi j hj hij
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hInj' i j h hj hij)
    · exact h
    · exact False.elim (hInj' j i h hi hij.symm)
  change Tendsto (fun m => ∑ i ∈ Finset.range (k m), J m i) atTop
    (𝓝 (∑ j ∈ Finset.range N, Z j))
  apply (tendsto_congr' hEventually).2
  apply tendsto_finsetSum
  intro j hj
  have hj' := Finset.mem_range.1 hj
  have hends := right_closed_cell_endpoints_tendsto u Δ hΔ hWidth (T j) (fun m => c m j)
    (fun m => hcell m j hj')
  exact hIndividual j hj' (fun m => c m j) hends.1 hends.2
